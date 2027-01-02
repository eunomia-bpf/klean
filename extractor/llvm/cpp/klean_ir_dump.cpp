// LLVM 19 reader for the SSA interchange format.
#include <llvm/ADT/StringExtras.h>
#include <llvm/ADT/StringMap.h>
#include <llvm/AsmParser/LLLexer.h>
#include <llvm/AsmParser/Parser.h>
#include <llvm/BinaryFormat/Dwarf.h>
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DebugInfo.h>
#include <llvm/IR/InlineAsm.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/ConstantRange.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/NoFolder.h>
#include <llvm/IR/ValueHandle.h>
#include <llvm/IR/ModuleSlotTracker.h>
#include <llvm/IR/Operator.h>
#include <llvm/IRReader/IRReader.h>
#include <llvm/Support/JSON.h>
#include <llvm/Support/SourceMgr.h>
#include <set>

using namespace llvm;
using namespace std;
using O = json::Object;
using A = json::Array;
using J = json::Value;
using S = StringRef;

namespace {
template<class F> string render(F write) {
  string s;
  raw_string_ostream os(s);
  write(os);
  return s;
}
string type(Type *t) {
  return render([&](raw_ostream &os) { t->print(os, false, true); });
}
string escaped(S s) {
  return render([&](raw_ostream &os) { printEscapedString(s, os); });
}
bool digits(S s) { return !s.empty() && all_of(s, isDigit); }
bool integer(S s) { return s.consume_front("i") && digits(s); }
bool decimal(S s) { s.consume_front("-"); return digits(s); }
J nullable(S s) { return s.empty() ? J(nullptr) : J(s.str()); }
bool oneOf(S s, initializer_list<S> choices) { return is_contained(choices, s); }

// Keep the same refusal boundary for tracked pairs and checked arithmetic.
void aggregate(O &o, S ty, A values, ArrayRef<unsigned> indices) {
  if (indices.size() != 1) return;
  unsigned idx = indices.front();
  S v = *values[0].getAsString();
  S t = ty;
  if (t.consume_front("{") && t.consume_back("}") && idx < 2 && v.starts_with("%")) {
    auto [left, right] = t.split(',');
    if (integer(left.trim()) && right.trim() == "i1") {
      o["ty"] = ty.str();
      o["v"] = v.str();
      o["idx"] = idx;
      if (values.size() == 2) o["insert"] = values[1];
      return;
    }
  }
  o["members"] = std::move(values);
  o["member"] = idx;
}

void checked(O &o, S name, S ret) {
  if (!name.consume_front("llvm.") || !o.getString("result") ||
      o.getString("op") != "call") return;
  auto [op, suffix] = name.split('.');
  if (!oneOf(op, {"sadd","uadd","ssub","usub","smul","umul"}) ||
      !suffix.consume_front("with.overflow.") || !integer(suffix)) return;
  if (!ret.consume_front("{") || !ret.consume_back("}")) return;
  auto [x,y] = ret.split(',');
  auto &args = *o.getArray("args"), &types = *o.getArray("arg_tys");
  if (x.trim() != suffix || y.trim() != "i1" || args.size() != 2) return;
  for (unsigned i : {0,1}) {
    S v = *args[i].getAsString();
    if (types[i].getAsString() != suffix || !(v.starts_with("%") ||
        decimal(v) || oneOf(v, {"true","false","poison"}))) return;
  }
  o["checked"] = A{op.drop_front().str(), op.front() == 's', suffix.drop_front().str()};
}
void bundles(O &o, A b) {
  if (b.empty()) return;
  o["bundles"] = std::move(b);
  if (o.getString("callee") != "llvm.assume") {
    o["call_op"] = o["op"];
    o["op"] = "extram";
  }
}
void assembly(O &o, S triple, S ret, S text, S constraints, A flags, A operands) {
  bool jump = o.getString("op") == "callbr";
  A clobbers;
  SmallVector<S> items;
  constraints.split(items, ',');
  for (S item : items)
    if (item.consume_front("~{") && item.consume_back("}")) clobbers.push_back(item.str());
  o["sideeffect"] = is_contained(flags, J("sideeffect"));
  o[jump ? "asm" : "text"] = text.str();
  if (!jump && o.getString("op") != "invoke") o["op"] = "call_asm";
  o["site"] = O{{"triple",triple.str()},{"callbr",jump},{"signature",ret.str()},
                {"text",text.str()},{"constraints",constraints.str()},
                {"clobbers",std::move(clobbers)},{"flags",std::move(flags)},
                {"operands",std::move(operands)}};
}

J interval(Attribute attr) {
  const auto &r=attr.getRange();
  return A{to_string(r.getBitWidth()),llvm::toString(r.getLower(),10,true),
           llvm::toString(r.getUpper(),10,true)};
}

struct Reader {
  Module &m;
  ModuleSlotTracker slots;
  const DataLayout &dl;
  explicit Reader(Module &m) : m(m), slots(&m), dl(m.getDataLayout()) {}

  string val(const Value *v, bool typed=false) {
    if (!typed && v->hasName() && v->getName().contains('\t') && !isa<GlobalValue>(v))
      return "%\"" + v->getName().str() + "\"";
    return render([&](raw_ostream &os) { v->printAsOperand(os,typed,slots); });
  }
  string flow(Value *v) {
    if (auto *b = dyn_cast<BlockAddress>(v))
      return "blockaddress:" + val(b->getBasicBlock()).substr(1);
    if (auto *c = dyn_cast<ConstantExpr>(v); c && v->getType()->isPointerTy()) {
      if (c->getOpcode() == Instruction::IntToPtr && dl.getPointerTypeSizeInBits(v->getType()) == 64 &&
          !dl.isNonIntegralPointerType(v->getType()))
        if (auto *n = dyn_cast<ConstantInt>(c->getOperand(0)))
          return to_string(n->getValue().zextOrTrunc(64).getZExtValue());
      return "poison";
    }
    return val(v);
  }
  string raw(Instruction &i) {
    string line = render([&](raw_ostream &os) { i.print(os,slots); });
    S s = S(line).trim();
    if (!i.getType()->isVoidTy()) s = s.split(" = ").second;
    if (isa<LoadInst,StoreInst,AllocaInst>(i)) {
      bool quoted = false;
      for (size_t n=0; n<s.size(); ++n) {
        if (s[n]=='"') quoted = !quoted;
        if (!quoted && s.substr(n).starts_with(", !")) return s.take_front(n).str();
      }
    }
    return s.str();
  }
  void call(O &o, CallBase &c) {
    auto *f = c.getCalledFunction();
    auto *operand = c.getCalledOperand();
    string ret = type(c.getType());
    A args, types, operands;
    for (auto &arg : c.args()) {
      auto *t = arg->getType();
      string attr = c.getAttributes().getParamAttrs(args.size()).getAsString();
      args.push_back(val(arg));
      types.push_back(type(t));
      operands.push_back(type(t) + " " + (attr.empty()?"":attr+" ") + val(arg));
    }
    o["args"] = std::move(args);
    if (auto *cb = dyn_cast<CallBrInst>(&c)) {
      o["t"] = val(cb->getDefaultDest());
      A other;
      for (auto *b : cb->getIndirectDests()) other.push_back(val(b));
      o["other"] = std::move(other);
    }
    if (auto *iv = dyn_cast<InvokeInst>(&c)) {
      o["t"] = val(iv->getNormalDest());
      o["unwind"] = val(iv->getUnwindDest());
      o["raw"] = raw(c);
    }
    if (auto *ia = dyn_cast<InlineAsm>(operand)) {
      A flags;
      if (ia->hasSideEffects()) flags.push_back("sideeffect");
      if (ia->isAlignStack()) flags.push_back("alignstack");
      if (ia->getDialect() == InlineAsm::AD_Intel) flags.push_back("inteldialect");
      if (ia->canThrow()) flags.push_back("unwind");
      assembly(o,m.getTargetTriple(),ret,escaped(ia->getAsmString()),
               escaped(ia->getConstraintString()),std::move(flags),std::move(operands));
    } else {
      string target = val(operand);
      bool direct = S(target).starts_with("@");
      o["callee"] = direct ? J(target.substr(1)) : J(nullptr);
      o["indirect"] = !direct;
      o["operand"] = target;
      o["arg_tys"] = std::move(types);
      if (c.getType()->isIntegerTy() && c.getType()->getIntegerBitWidth() <= 64)
        o["ret_ty"] = ret;
      if (direct) checked(o,S(target).drop_front(),ret);
      if (!direct) {
        if (auto *md = c.getMetadata(LLVMContext::MD_callees)) {
          A names;
          for (auto &item : md->operands()) {
            if (!item) names.push_back(nullptr);
            else if (auto *g = mdconst::dyn_extract<GlobalValue>(item))
              names.push_back(val(g).substr(1));
            else break;
          }
          if (names.size()==md->getNumOperands()) o["callees"] = std::move(names);
        }
      }
      A promises, ranges;
      bool intrinsic = f && f->getName().starts_with("llvm.");
      auto attrs = [&](AttributeList list) {
        for (auto a : list.getRetAttrs()) {
          if (intrinsic && a.hasAttribute(Attribute::Range)) {
            ranges.push_back(interval(a));
          } else if (!intrinsic && oneOf(S(a.getAsString()).split('(').first.split(' ').first,{"nonnull","noalias","align",
                      "dereferenceable","dereferenceable_or_null","nofpclass","range"}))
            promises.push_back(a.getAsString());
        }
        for (unsigned j=0; j<c.arg_size(); ++j)
          if (intrinsic && list.hasParamAttr(j,Attribute::Range)) ranges.push_back(nullptr);
      };
      attrs(c.getAttributes());
      if (f && f->isDeclaration()) attrs(f->getAttributes());
      if (c.getMetadata(LLVMContext::MD_range)) {
        if (intrinsic) ranges.push_back(nullptr);
        else promises.push_back("!range");
      }
      if (!promises.empty()) o["ret_promises"] = std::move(promises);
      if (!ranges.empty()) o["call_ranges"] = std::move(ranges);
    }
    A b;
    for (unsigned j=0; j<c.getNumOperandBundles(); ++j) {
      auto bundle = c.getOperandBundleAt(j);
      A inputs;
      for (auto &use : bundle.Inputs) inputs.push_back(val(use,true));
      b.push_back(A{bundle.getTagName().str(),std::move(inputs)});
    }
    bundles(o,std::move(b));
  }

  O instruction(Instruction &i) {
    O o{{"op",i.getOpcodeName()},{"result",nullptr}};
    if (!i.getType()->isVoidTy() && !(isa<CallBase>(i) && !i.hasName() && i.use_empty()))
      o["result"] = val(&i);
    auto v = [&](unsigned k){return val(i.getOperand(k));};
    string ty = type(i.getType());
    if (auto *c = dyn_cast<CallBase>(&i)) {
      call(o,*c);
      if (c->hasFnAttr(Attribute::ReturnsTwice)) o["returns_twice"]=true;
    }
    else if (auto *b = dyn_cast<BranchInst>(&i)) {
      if (b->isConditional()) {
        o["op"]="cbr"; o["cond"]=val(b->getCondition());
        o["t"]=val(b->getSuccessor(0)); o["f"]=val(b->getSuccessor(1));
      } else o["target"]=val(b->getSuccessor(0));
    } else if (auto *r = dyn_cast<ReturnInst>(&i)) {
      Value *x=r->getReturnValue();
      o["ty"]=x?type(x->getType()):"void";
      o["v"]=x?J(flow(x)):J(nullptr);
    } else if (auto *s = dyn_cast<SwitchInst>(&i)) {
      Value *x=s->getCondition();
      if (x->getType()->getIntegerBitWidth()>64 || isa<UndefValue>(x))
        return O{{"op","extram"},{"raw",raw(i)},{"result",nullptr}};
      o["ty"]=type(x->getType());
      o["v"]=isa<ConstantInt>(x)?to_string(cast<ConstantInt>(x)->getZExtValue()):val(x);
      o["default"]=val(s->getDefaultDest());
      A cases;
      for (auto c : s->cases()) {
        if (c.getCaseValue()->getType()!=x->getType()) return O{{"op","extram"},{"raw",raw(i)},{"result",nullptr}};
        cases.push_back(A{c.getCaseValue()->getZExtValue(),val(c.getCaseSuccessor())});
      }
      o["cases"]=std::move(cases);
    } else if (auto *ib = dyn_cast<IndirectBrInst>(&i)) {
      o["op"]="extram"; o["addr"]=v(0); o["raw"]=raw(i);
      A targets;
      for (unsigned j=0; j<ib->getNumDestinations(); ++j)
        targets.push_back(val(ib->getDestination(j)));
      o["targets"]=std::move(targets);
    } else if (auto *p = dyn_cast<PHINode>(&i)) {
      A incoming;
      for (unsigned j=0; j<p->getNumIncomingValues(); ++j)
        incoming.push_back(A{flow(p->getIncomingValue(j)),val(p->getIncomingBlock(j))});
      o["ty"]=ty; o["incoming"]=std::move(incoming);
    } else if (auto *g = dyn_cast<GetElementPtrInst>(&i)) {
      if (!g->getNumIndices()) { o["op"]="extram"; o["raw"]=raw(i); return o; }
      o["op"]="gep"; o["elem"]=type(g->getSourceElementType());
      o["base"]=flow(g->getPointerOperand());
      if (g->getAddressSpace()) o["addrspace"]=g->getAddressSpace();
      if (i.getType()->isVectorTy()) o["vector"]=true;
      A steps;
      for (auto &x : g->indices()) steps.push_back(A{type(x->getType()),val(x)});
      o["steps"]=std::move(steps);
      if (g->isInBounds()) o["inbounds"]=true;
      if (g->hasNoUnsignedWrap()) o["nuw"]=true;
      if (g->hasNoUnsignedSignedWrap()) o["nusw"]=true;
      if (!m.getDataLayoutStr().empty() && g->getSourceElementType()->isSized()) {
        APInt off(dl.getIndexSizeInBits(g->getAddressSpace()),0);
        if (g->accumulateConstantOffset(dl,off) && off.isSignedIntN(60))
          o["offset_bits"]=off.getSExtValue()*8;
      }
    } else if (isa<LoadInst,StoreInst>(i)) {
      auto memory = [&](auto *a) {
        o["align"]=a->getAlign().value(); o["volatile"]=a->isVolatile();
        o["atomic"]=a->isAtomic(); o["ordering"]=toIRString(a->getOrdering());
        o["address"]=val(a->getPointerOperand());
      };
      if (auto *l = dyn_cast<LoadInst>(&i)) {
        memory(l); o["ty"]=ty;
        SmallVector<pair<unsigned,MDNode *>> md;
        SmallVector<S> names;
        i.getContext().getMDKindNames(names);
        i.getAllMetadataOtherThanDebugLoc(md);
        A attachments;
        for (auto [k,node] : md)
          if (!oneOf(names[k],{"annotation","DIAssignID","nosanitize"}))
            attachments.push_back(names[k].str());
        if (!attachments.empty()) o["attachments"]=std::move(attachments);
      } else {
        memory(cast<StoreInst>(&i));
        o["ty"]=type(i.getOperand(0)->getType()); o["value"]=v(0);
      }
      o["raw"]=raw(i);
    } else if (auto *a = dyn_cast<AllocaInst>(&i)) {
      o["ty"]=type(a->getAllocatedType()); o["raw"]=raw(i); o["align"]=a->getAlign().value();
      if (a->isArrayAllocation()) {
        o["count_ty"]=type(a->getArraySize()->getType()); o["count"]=v(0);
      }
      if (a->isUsedWithInAlloca()) o["unsupported_alloca_form"]="inalloca";
      if (a->isSwiftError()) o["unsupported_alloca_form"]="swifterror";
      if (a->getAddressSpace() && !dl.getAllocaAddrSpace())
        o["unsupported_alloca_form"]="addrspace("+to_string(a->getAddressSpace())+")";
    } else if (auto *cmp = dyn_cast<ICmpInst>(&i)) {
      o["ty"]=type(i.getOperand(0)->getType()); o["pred"]=cmp->getPredicateName(cmp->getPredicate());
      o["lhs"]=v(0); o["rhs"]=v(1);
    } else if (isa<SelectInst>(i)) {
      o["ty"]=ty; o["cond"]=v(0); o["t"]=flow(i.getOperand(1)); o["f"]=flow(i.getOperand(2));
      if (i.getType()->isVectorTy()) o["vector"]=true;
    } else if (isa<FreezeInst>(i)) {
      o["ty"]=ty; o["v"]=flow(i.getOperand(0));
    } else if (isa<CastInst>(i)) {
      o["from"]=type(i.getOperand(0)->getType()); o["to"]=ty; o["v"]=flow(i.getOperand(0));
      O flags;
      if (auto *t=dyn_cast<TruncInst>(&i)) {
        if (t->hasNoSignedWrap()) flags["nsw"]=true;
        if (t->hasNoUnsignedWrap()) flags["nuw"]=true;
      }
      if (isa<ZExtInst>(i) && i.hasNonNeg()) flags["nneg"]=true;
      if (!flags.empty()) o["flags"]=std::move(flags);
    } else if (i.isBinaryOp() && i.getType()->isIntOrIntVectorTy()) {
      auto *w=dyn_cast<OverflowingBinaryOperator>(&i);
      auto *e=dyn_cast<PossiblyExactOperator>(&i);
      O flags{{"nsw",w && w->hasNoSignedWrap()},{"nuw",w && w->hasNoUnsignedWrap()},
              {"exact",e && e->isExact()}};
      if (auto *d=dyn_cast<PossiblyDisjointInst>(&i); d && d->isDisjoint()) flags["disjoint"]=true;
      o["flags"]=std::move(flags); o["ty"]=ty; o["lhs"]=v(0); o["rhs"]=v(1);
    } else if (isa<ExtractValueInst,InsertValueInst>(i)) {
      A values{v(0)};
      auto *x=dyn_cast<InsertValueInst>(&i);
      if (x) values.push_back(v(1));
      aggregate(o,type(i.getOperand(0)->getType()),std::move(values),
                x?x->getIndices():cast<ExtractValueInst>(i).getIndices());
      if (!o.get("idx")) o["raw"]=raw(i);
    } else if (!isa<UnreachableInst>(i)) o["raw"]=raw(i);
    return o;
  }

  O module() {
    A functions, layouts;
    for (auto *t : m.getIdentifiedStructTypes()) {
      if (!t->isSized() || dl.getTypeAllocSize(t).isScalable()) continue;
      auto *sl=dl.getStructLayout(t);
      A members;
      for (unsigned j=0; j<t->getNumElements(); ++j) {
        auto *field=t->getElementType(j);
        members.push_back(O{{"type_ref",type(field)},{"offset_bits",sl->getElementOffsetInBits(j).getFixedValue()},
                            {"size_bits",dl.getTypeAllocSizeInBits(field).getFixedValue()}});
      }
      layouts.push_back(O{{"ref",type(t)},{"size_bits",dl.getTypeAllocSizeInBits(t).getFixedValue()},
                          {"align_bits",dl.getABITypeAlign(t).value()*8},{"packed",t->isPacked()},
                          {"members",std::move(members)}});
    }
    DebugInfoFinder finder;
    finder.processModule(m);
    A records;
    for (DIType *t : finder.types()) {
      auto *record=dyn_cast_or_null<DICompositeType>(t);
      if (!record || record->getTag()!=dwarf::DW_TAG_structure_type) continue;
      A fields;
      for (auto *node : record->getElements())
        if (auto *field=dyn_cast<DIDerivedType>(node); field && field->getTag()==dwarf::DW_TAG_member)
          fields.push_back(O{{"name",field->getName().str()},{"offset_bits",field->getOffsetInBits()},
                             {"size_bits",field->getSizeInBits()}});
      records.push_back(O{{"name",t->getName().str()},{"size_bits",t->getSizeInBits()},
                        {"members",std::move(fields)}});
    }
    A singles;
    bool twice=false;
    for (auto &f : m) {
      bool repeat=f.hasFnAttribute(Attribute::ReturnsTwice);
      if (!repeat) singles.push_back(val(&f).substr(1));
      twice |= repeat;
      if (f.isDeclaration()) continue;
      slots.incorporateFunction(f);
      A blocks, names, types;
      for (auto &arg : f.args()) {
        names.push_back(val(&arg)); types.push_back(type(arg.getType()));
      }
      if (f.isVarArg()) { names.push_back(""); types.push_back("."); }
      for (BasicBlock &block : f) {
        A instructions;
        for (auto &i : block) {
          if (isa<DbgInfoIntrinsic>(i)) continue;
          instructions.push_back(instruction(i));
        }
        blocks.push_back(A{val(&block).substr(1),std::move(instructions)});
      }
      A tags;
      if (auto *sp=f.getSubprogram())
        if (auto *annotations=dyn_cast_or_null<MDTuple>(sp->getRawAnnotations()))
        for (auto &n : annotations->operands())
          if (auto *tuple=dyn_cast_or_null<MDTuple>(n); tuple && tuple->getNumOperands()==2) {
            auto *key=dyn_cast_or_null<MDString>(tuple->getOperand(0));
            auto *value=dyn_cast_or_null<MDString>(tuple->getOperand(1));
            if (key && value && key->getString()=="btf_decl_tag") tags.push_back(value->getString().str());
          }
      functions.push_back(O{{"name",val(&f).substr(1)},{"ret",type(f.getReturnType())},
                            {"ptypes",std::move(types)},{"pnames",std::move(names)},
                            {"attributes",f.getAttributes().getFnAttrs().getAsString()},
                            {"btf_decl_tags",std::move(tags)},{"blocks",std::move(blocks)}});
    }
    return O{{"functions",std::move(functions)},{"layouts",std::move(layouts)},
             {"dwarf",std::move(records)},{"triple",m.getTargetTriple()},
             {"layout",nullable(m.getDataLayoutStr())},{"single",std::move(singles)},
             {"twice",twice},{"native",true}};
  }
};

// Snippets may lack declarations, a terminator or a containing function.
// LLVM's lexer still yields source ranges in these cases. Keep groups intact,
// so an unreadable operand cannot silently become two valid operands.
using Parts = vector<S>;
struct Fragments {
  LLVMContext context;
  O nodes, lists, named, declarations;
  A functions, singles;
  S triple;
  J layout=nullptr;
  bool twice=false;

  Parts split(S input, bool comma=false) {
    Parts out;
    if (input.trim().empty()) return out;
    SourceMgr sm;
    SMDiagnostic err;
    auto id=sm.AddNewSourceBuffer(MemoryBuffer::getMemBufferCopy(input),SMLoc());
    S buf=sm.getMemoryBuffer(id)->getBuffer();
    LLLexer lex(buf,sm,err,context);
    size_t start=0;
    int depth=0;
    while (lex.Lex()!=lltok::Eof) {
      size_t i=lex.getLoc().getPointer()-buf.data();
      if (i>=input.size()) break;
      char c=input[i];
      bool cut=comma ? c==',' : i>start && isSpace(input[i-1]);
      if (depth==0 && cut) {
        S part=input.slice(start,i).trim();
        if (comma || !part.empty()) out.push_back(part);
        start=i+int(comma);
      }
      if (S("([{<").contains(c)) ++depth;
      if (S(")]}>").contains(c)) --depth;
    }
    out.push_back(input.drop_front(start).trim());
    return out;
  }
  static S unbox(S s) { return s.size()<2?S():s.drop_front().drop_back().trim(); }
  static S head(S &s) {
    s=s.trim();
    size_t pos=0;
    bool quote=false;
    int depth=0;
    for (char c : s) {
      if (c=='"') quote=!quote;
      if (!quote) {
        if (!depth && isSpace(c)) break;
        if (S("([{<").contains(c)) ++depth;
        if (S(")]}>").contains(c)) --depth;
      }
      ++pos;
    }
    S part=s.take_front(pos);
    s=s.drop_front(pos).trim();
    return part;
  }
  static S takeType(S &s) {
    S t=head(s);
    if (t=="ptr" && s.starts_with("addrspace(")) {
      S a=head(s);
      return S(t.begin(),a.end()-t.begin());
    }
    return t;
  }
  static S bare(S s) {
    while (!s.empty()) {
      S t=head(s);
      if (t=="align") {head(s); continue;}
      if (oneOf(t.split('(').first,{"noundef","zeroext","signext","nonnull","noalias",
        "nocapture","readonly","writeonly","returned","inreg","immarg","nest","byval","byref",
        "sret","elementtype","dereferenceable","dereferenceable_or_null","nofpclass","range",
        "swiftself","swifterror","captures","initializes"})) continue;
      if (oneOf(t,{"getelementptr","inttoptr","ptrtoint","bitcast","blockaddress","addrspacecast","metadata"})
          && !s.empty()) return S(t.begin(),s.end()-t.begin());
      return t;
    }
    return {};
  }
  static string flow(S ty,S s) {
    s=s.trim();
    if (!ty.starts_with("ptr")) return bare(s).str();
    if (s.starts_with("blockaddress(")) return unbox(s.drop_front(12)).split('%').second.empty()
        ?"poison":"blockaddress:"+unbox(s.drop_front(12)).split('%').second.str();
    if (s.starts_with("inttoptr")) return s.str();
    if (((s.starts_with("%") || s.starts_with("@")) && bare(s)==s) || oneOf(s,{"null","poison","undef","zeroinitializer"}))
      return s.str();
    return "poison";
  }
  static S resultType(S prefix,O &o) {
    A promises;
    S ret;
    while (!prefix.empty()) {
      S t=takeType(prefix);
      if (t=="align") {
        promises.push_back("align "+head(prefix).str());
      } else if (oneOf(t.split('(').first,{"noalias","nonnull","range","dereferenceable",
                                              "dereferenceable_or_null","nofpclass"}))
        promises.push_back(t.str());
      else if (integer(t) || t.starts_with("ptr") || t.starts_with("%") || t.starts_with("{") ||
               t.starts_with("<") || oneOf(t,{"void","double","float","half"})) ret=t;
    }
    if (!promises.empty()) o["ret_promises"]=std::move(promises);
    return ret;
  }
  bool call(O &o,S body,S op,S metadata) {
    Parts words=split(body);
    A args, types, operands, flags, extra;
    S target, ret, asmText, constraints, list;
    bool inAsm=false;
    size_t n=0;
    for (;n<words.size();++n) {
      S w=words[n];
      if (w=="asm") {
        ret=resultType(body.take_front(w.begin()-body.begin()),o);
        inAsm=true; continue;
      }
      if (inAsm) {
        if (!w.starts_with("\"")) {flags.push_back(w.str()); continue;}
        if (!w.consume_back(",") || ++n>=words.size()) return false;
        asmText=unbox(w);
        w=words[n];
        auto end=w.find('"',1);
        if (end==S::npos) return false;
        constraints=unbox(w.take_front(end+1));
        list=w.drop_front(end+1); break;
      }
      if (w.starts_with("%") || w.starts_with("@") || w.starts_with("null(") ||
          w.starts_with("poison(") || w.starts_with("undef(")) {
        size_t p=w.size()>1 && w[1]=='"' ? w.find('"',2)+1 : w.find('(');
        if (p==S::npos || p>=w.size()) continue;
        target=w.take_front(p); list=w.drop_front(p);
      } else if (oneOf(w,{"inttoptr","bitcast","addrspacecast"}) && n+1<words.size()) {
        S t=words[++n]; auto at=t.rfind(")(");
        if (at==S::npos) return false;
        target=S(w.begin(),t.begin()+at+1-w.begin()); list=t.drop_front(at+1);
      } else continue;
      ret=resultType(body.take_front(w.begin()-body.begin()),o);
      break;
    }
    if (!list.starts_with("(") || !list.ends_with(")")) return false;
    bool plain=true;
    for (S part : split(unbox(list),true)) {
      if (part.empty()) return false;
      operands.push_back(part.str());
      S t=takeType(part), v=bare(part);
      if (part!=v) plain=false;
      args.push_back(t=="metadata"?"metadata "+v.str():v.str()); types.push_back(t.str());
    }
    o["args"]=std::move(args);
    if (inAsm) assembly(o,triple,ret,asmText,constraints,std::move(flags),std::move(operands));
    else {
      bool direct=target.starts_with("@");
      o["operand"]=target.str(); o["indirect"]=!direct;
      o["callee"]=direct?J(target.drop_front().str()):J(nullptr);
      o["arg_tys"]=std::move(types);
      unsigned width;
      if (integer(ret) && !ret.drop_front().getAsInteger(10,width) && width<=64) o["ret_ty"]=ret.str();
      if (plain && direct && n+1==words.size()) checked(o,target.drop_front(),ret);
      if (target.starts_with("@llvm.")) {
        o.erase("ret_promises");
        if (body.contains("range(") || metadata.contains("!range")) o["call_ranges"]=A{nullptr};
      } else if (metadata.contains("!range")) {
        if (!o.get("ret_promises")) o["ret_promises"]=A{};
        o.getArray("ret_promises")->push_back("!range");
      }
      if (!direct && metadata.contains("!callees")) {
        S ref=metadata.split("!callees").second.trim().split(',').first.trim();
        if (auto *values=lists.getArray(ref)) {
          A names;
          for (auto &j : *values) {
            S item=*j.getAsString();
            if (item=="null") names.push_back(nullptr);
            else if (takeType(item).starts_with("ptr") && item.consume_front("@")) names.push_back(item.str());
            else break;
          }
          if (names.size()==values->size()) o["callees"]=std::move(names);
        }
      }
    }
    ++n;
    while (n<words.size() && words[n].starts_with("#")) ++n;
    if (n<words.size() && words[n].starts_with("[")) {
      S b=words[n++];
      for (S part : split(unbox(b),true)) {
        auto [name,params]=part.split('(');
        if (!b.ends_with("]") || !params.ends_with(")") || !name.trim().starts_with("\"")) {
          extra=A{J(A{"__residual__",A{b.str()}})}; break;
        }
        A values;
        for (S item : split(params.drop_back(),true)) values.push_back(item.str());
        extra.push_back(A{unbox(name.trim()).str(),std::move(values)});
      }
      if (op=="call" && n<words.size()) extra=A{J(A{"__residual__",A{b.str()}})};
    }
    if (op=="callbr") {
      if (n+4!=words.size() || words[n]!="to" || words[n+1]!="label" ||
          !words[n+2].starts_with("%") || !words[n+3].starts_with("[") ||
          !words[n+3].ends_with("]")) return false;
      o["t"]=words[n+2].str();
      A dest;
      for (S item : split(unbox(words[n+3]),true)) {
        if (head(item)!="label" || !item.starts_with("%") || head(item).empty() || !item.empty()) return false;
      }
      for (S item : split(unbox(words[n+3]),true)) dest.push_back(item.drop_front(5).trim().str());
      o["other"]=std::move(dest);
    }
    if (op=="invoke") o["raw"]="invoke "+body.str();
    bundles(o,std::move(extra));
    return true;
  }

  O instruction(S line) {
    S result, metadata;
    if (line.starts_with("%")) {
      result=head(line);
      if (line.consume_front("=")) line=line.trim();
      else if (auto p=result.find('=');p!=S::npos) result=result.take_front(p);
    }
    auto fail=[&](){return O{{"op","extram"},{"result",nullable(result)},{"raw",line.str()}};};
    Parts chunks=split(line,true);
    A attached;
    for (S chunk : chunks) {
      if (chunk.starts_with("!") && chunk.contains(" !")) {
        S key=chunk.split(' ').first.drop_front();
        if (metadata.empty()) {
          metadata=S(chunk.begin(),line.end()-chunk.begin());
          line=line.take_front(chunk.begin()-line.begin()).rtrim().drop_back().trim();
        }
        if (!oneOf(key,{"dbg","DIAssignID","annotation","nosanitize"})) attached.push_back(key.str());
      }
    }
    auto last=line.rsplit(" #");
    if (digits(last.second)) line=last.first;
    S rest=line, op=head(rest);
    if (oneOf(op,{"tail","musttail","notail"})) op=head(rest);
    O o{{"result",nullable(result)},{"op",op.str()}};
    Parts parts=split(rest,true);
    if (op=="load" || op=="store") {
      o["raw"]=line.str();
      if (!attached.empty()) o["attachments"]=std::move(attached);
    } else if (op=="ret") {
      if (!result.empty() || parts.size()!=1) return fail();
      S ty=takeType(rest);
      if ((ty=="void")!=rest.empty()) return fail();
      o["ty"]=ty.str(); o["v"]=rest.empty()?J(nullptr):J(flow(ty,rest));
    } else if (op=="unreachable") {
      if (!result.empty() || !rest.empty()) return fail();
    } else if (op=="br") {
      if (!result.empty()) return fail();
      if (parts.size()==1 && head(parts[0])=="label" && parts[0].starts_with("%"))
        o["target"]=parts[0].str();
      else if (parts.size()==3 && head(parts[0])=="i1" && head(parts[1])=="label" &&
               head(parts[2])=="label" && parts[1].starts_with("%") && parts[2].starts_with("%")) {
        o["op"]="cbr"; o["cond"]=parts[0].str(); o["t"]=parts[1].str(); o["f"]=parts[2].str();
      } else return fail();
    } else if (op=="indirectbr") {
      if (parts.size()!=2 || !takeType(parts[0]).starts_with("ptr") ||
          !parts[1].starts_with("[") || !parts[1].ends_with("]")) return fail();
      A targets;
      for (S part : split(unbox(parts[1]),true)) {
        if (head(part)!="label" || !part.starts_with("%")) return fail();
        targets.push_back(part.str());
      }
      o["op"]="extram"; o["raw"]=line.str(); o["targets"]=std::move(targets); o["addr"]=parts[0].str();
    } else if (op=="switch") {
      if (parts.size()!=2) return fail();
      S t=head(parts[0]);
      unsigned bits;
      if (!integer(t) || t.drop_front().getAsInteger(10,bits) || bits>64 || !bits ||
          head(parts[1])!="label") return fail();
      S dest=head(parts[1]);
      if (!dest.starts_with("%") || !parts[1].starts_with("[") || !parts[1].ends_with("]")) return fail();
      auto word=[bits](S v)->optional<uint64_t>{
        if (bits==1 && (v=="true" || v=="false")) return v=="true";
        if (!decimal(v)) return nullopt;
        return APInt(bits,v,10).getZExtValue();
      };
      o["ty"]=t.str(); o["default"]=dest.str();
      if (auto w=word(parts[0])) o["v"]=to_string(*w);
      else if (parts[0].starts_with("%")) o["v"]=parts[0].str();
      else return fail();
      S rows=unbox(parts[1]);
      A cases;
      set<uint64_t> seen;
      while (!rows.empty()) {
        if (head(rows)!=t || !rows.contains(',')) return fail();
        auto w=word(rows.split(',').first.trim());
        rows=rows.split(',').second;
        if (!w || !seen.insert(*w).second || head(rows)!="label") return fail();
        S label=head(rows);
        if (!label.starts_with("%")) return fail();
        cases.push_back(A{*w,label.str()});
      }
      o["cases"]=std::move(cases);
    } else if (oneOf(op,{"call","invoke","callbr"})) {
      if (!call(o,rest,op,metadata)) return fail();
    } else if (op=="alloca") {
      if (parts.empty()) return fail();
      S t=parts[0], ty=takeType(t);
      if (oneOf(ty,{"inalloca","swiftself","swifterror","preallocated"})) {
        o["unsupported_alloca_form"]=ty.str(); ty=takeType(t);
      }
      o["ty"]=ty.str(); o["raw"]=line.str(); o["align"]=nullptr;
      for (size_t j=1;j<parts.size();++j) {
        S arg=parts[j],k=takeType(arg);
        unsigned a;
        if (k=="align" && !arg.getAsInteger(10,a) && a && !o.getInteger("align")) o["align"]=a;
        else if (k=="addrspace(0)") continue;
        else if (j==1 && (integer(k)||k.starts_with("<")||k=="ptr")) {
          o["count_ty"]=k.str(); o["count"]=arg.str();
        } else o["unsupported_alloca_form"]=parts[j].str();
      }
    } else if (op=="getelementptr") {
      if (parts.size()<3) return fail();
      S elem=parts[0];
      while (!elem.empty()) {
        S tail=elem,k=head(tail);
        if (k.starts_with("inrange(") && k.ends_with(")")) {
          auto [lo,hi]=unbox(k.drop_front(7)).split(',');
          if (!decimal(lo.trim()) || !decimal(hi.trim())) break;
        } else if (!oneOf(k,{"inbounds","nuw","nusw"})) break;
        else o[k.str()]=true;
        elem=tail;
      }
      S ty=takeType(parts[1]);
      if (ty.starts_with("<")) o["vector"]=true;
      if (ty.starts_with("ptr addrspace(")) {
        unsigned space;
        if (!unbox(ty.drop_front(13)).getAsInteger(10,space)) o["addrspace"]=space;
      }
      o["op"]="gep"; o["elem"]=elem.str(); o["base"]=flow(ty,parts[1]);
      A steps;
      for (size_t j=2;j<parts.size();++j) {
        S t=takeType(parts[j]);
        if (parts[j].empty()) return fail();
        if (t.starts_with("<")) o["vector"]=true;
        steps.push_back(A{t.str(),bare(parts[j]).str()});
      }
      o["steps"]=std::move(steps);
    } else if (oneOf(op,{"add","sub","mul","and","or","xor","shl","lshr","ashr","udiv","sdiv","urem","srem","icmp"})) {
      if (parts.size()!=2) return fail();
      S t=head(parts[0]);
      if (op=="icmp") {
        if (t=="samesign") { o["samesign"]=true; t=head(parts[0]); }
        if (!oneOf(t,{"eq","ne","ugt","uge","ult","ule","sgt","sge","slt","sle"})) return fail();
        o["pred"]=t.str(); t=takeType(parts[0]);
      } else {
        O flags{{"nsw",false},{"nuw",false},{"exact",false}};
        while (oneOf(t,{"nuw","nsw","exact","disjoint"})) { flags[t.str()]=true; t=head(parts[0]); }
        if (!integer(t) && t!="ptr" && !t.starts_with("<")) return fail();
        o["flags"]=std::move(flags);
      }
      if (parts[0].empty() || parts[1].empty()) return fail();
      if (op!="icmp" && parts[1].starts_with(t) && parts[1].drop_front(t.size()).starts_with(" ")) head(parts[1]);
      o["ty"]=t.str(); o["lhs"]=parts[0].str(); o["rhs"]=parts[1].str();
    } else if (oneOf(op,{"zext","sext","trunc","bitcast","ptrtoint","inttoptr","addrspacecast","sitofp","uitofp","fptosi","fptoui"})) {
      if (parts.size()!=1) return fail();
      O flags;
      S t=takeType(rest);
      while ((op=="trunc" && (t=="nsw" || t=="nuw")) || (op=="zext" && t=="nneg")) {
        flags[t.str()]=true; t=takeType(rest);
      }
      if (!flags.empty()) o["flags"]=std::move(flags);
      Parts words=split(rest);
      if (count(words.begin(),words.end(),"to")!=1 || words.front()=="to" || words.back()=="to") return fail();
      S sep=*find(words.begin(),words.end(),"to");
      S src=rest.take_front(sep.begin()-rest.begin()).trim(), tail=rest.drop_front(sep.end()-rest.begin()).trim();
      S dest=takeType(tail);
      if (!tail.empty()) return fail();
      o["from"]=t.str(); o["to"]=dest.str(); o["v"]=flow(t,src);
    } else if (op=="select") {
      if (parts.size()!=3) return fail();
      S c=head(parts[0]), t=takeType(parts[1]), rhs=parts[2], u=takeType(parts[2]);
      if (parts[2].empty() && (decimal(rhs)||rhs.starts_with("%"))) {parts[2]=rhs; u=t;}
      if ((c!="i1" && !c.starts_with("<")) || parts[0].empty() || parts[1].empty() || parts[2].empty()) return fail();
      o["ty"]=t.str(); o["cond"]=parts[0].str(); o["t"]=flow(t,parts[1]); o["f"]=flow(u,parts[2]);
      if (c!="i1" || (t.starts_with("<") && !t.starts_with("<{"))) o["vector"]=true;
    } else if (op=="phi") {
      S t=takeType(rest); A incoming;
      for (S part : split(rest,true)) {
        if (!part.starts_with("[") || !part.ends_with("]")) return fail();
        Parts pair=split(unbox(part),true);
        if (pair.size()!=2 || !pair[1].starts_with("%")) return fail();
        incoming.push_back(A{flow(t,pair[0]),pair[1].str()});
      }
      o["ty"]=t.str(); o["incoming"]=std::move(incoming);
    } else if (op=="freeze") {
      S ty=takeType(rest);
      if (parts.size()!=1 || rest.empty()) return fail();
      o["ty"]=ty.str(); o["v"]=flow(ty,rest);
    } else if (op=="insertvalue" || op=="extractvalue") {
      unsigned n=op=="insertvalue"?3:2, idx;
      if (parts.size()!=n || !digits(parts.back()) ||
          parts.back().ltrim('0').getAsInteger(10,idx)) {
        if (parts.size()!=n || !digits(parts.back()) || !parts.back().ltrim('0').empty()) return fail();
        idx=0;
      }
      S ty=takeType(parts[0]);
      if (parts[0].empty()) return fail();
      A values{parts[0].str()};
      if (n==3) {
        S t=takeType(parts[1]);
        if (parts[1].empty()) return fail();
        if (parts.back().size()==1 && ty.starts_with("{") && unbox(ty).split(',').second.trim()=="i1" && idx<2 && parts[0].starts_with("%") &&
            (t!= (idx?S("i1"):unbox(ty).split(',').first.trim()) ||
            !(decimal(parts[1]) || (parts[1].starts_with("%") && bare(parts[1])==parts[1]) || oneOf(parts[1],{"true","false","poison","undef","zeroinitializer"})))) return fail();
        values.push_back(parts[1].str());
      }
      aggregate(o,parts.back().size()==1?ty:S(),std::move(values),{idx});
      if (!o.get("idx")) o["raw"]=line.str();
    } else if (oneOf(op,{"atomicrmw","cmpxchg","fence","extractelement","insertelement","shufflevector",
                           "va_arg","fadd","fsub","fmul","fdiv","frem","fneg","fcmp","fptrunc","fpext",
                           "landingpad","resume","catchswitch"})) o["raw"]=line.str();
    else return fail();
    return o;
  }

  static S clean(S line, int &depth) {
    bool quote=false;
    size_t pos=0;
    for (char c : line) {
      if (c=='"') quote=!quote;
      if (!quote) {
        if (c==';') break;
        if (S("([{<").contains(c)) ++depth;
        if (S(")]}>").contains(c)) --depth;
      }
      ++pos;
    }
    return line.take_front(pos).trim();
  }
  void metadata(S s) {
    auto [key, value]=s.split(" = ");
    value.consume_front("distinct ");
    if (value.consume_front("!{") && value.consume_back("}")) {
      A items;
      for (S part : split(value,true)) items.push_back(part.str());
      lists[key.str()]=std::move(items);
    } else if (value.starts_with("!DI") && value.ends_with(")")) {
      auto [kind, fields]=value.split('(');
      if (!oneOf(kind,{"!DILocalVariable","!DICompositeType","!DIDerivedType","!DIBasicType",
          "!DISubrange","!DISubprogram","!DILocation","!DILexicalBlock","!DILexicalBlockFile"})) return;
      O node{{"kind",kind.drop_front().str()}};
      for (S field : split(fields.drop_back(),true)) {
        auto [name,v]=field.split(": ");
        if (!v.empty()) node[name.str()]=v.trim('"').str();
      }
      nodes[key.str()]=std::move(node);
    }
  }
  void debug(S s, A &bindings, O &locations) {
    if (s.contains("getelementptr") && s.contains(", !dbg !")) {
      S reg=head(s);
      locations[reg.str()]=s.split(", !dbg ").second.split(',').first.trim().str();
      return;
    }
    if (s.starts_with("tail ")) s=s.drop_front(5);
    if (!(s.consume_front("#dbg_") || s.consume_front("call void @llvm.dbg."))) return;
    auto [kind,rest]=s.split('(');
    if (!oneOf(kind,{"value","declare","assign"})) return;
    S loc=s.split(", !dbg ").second.split(',').first;
    Parts p=split(rest.rsplit(')').first,true);
    for (auto &arg : p) arg.consume_front("metadata ");
    if (p.size()<3 || p[2]!="!DIExpression()") return;
    unsigned address=kind=="assign"?4:0;
    if (address && (p.size()<6 || p[5]!="!DIExpression()")) return;
    if (p.size()==(address?7:4)) loc=p.back();
    S ptr=p[address];
    if (ptr.consume_front("ptr %"))
      bindings.push_back(A{"%"+ptr.str(),p[1].str(),kind=="value",nullable(loc)});
  }

  // Keep source references for callers that join the extracted SSA with
  // metadata or type IDs in the original assembly, before slot renumbering.
  void sourceInfo(S text,O &out) {
    SmallVector<S> lines;
    text.split(lines,'\n');
    StringMap<O *> defs;
    for (J &fn : *out.getArray("functions"))
      defs[*fn.getAsObject()->getString("name")]=fn.getAsObject();
    O constrained;
    for (size_t n=0;n<lines.size();++n) {
      S h=lines[n].trim();
      if (h.starts_with("%") && h.contains(" = type ")) {
        auto [ref,body]=h.split(" = type ");
        (*out.getObject("types"))[ref.str()]=body.str();
      }
      if (h.starts_with("!") && out.getArray("functions")->empty()) metadata(h);
      if (h.starts_with("target") && h.contains("datalayout") && h.contains('\\')) out["layout"]=false;
      if (h.starts_with("declare ") && h.contains("range")) {
        // Intrinsic upgrading can replace declaration attributes. Parse the
        // original signature under an ordinary name to keep the caller's bounds.
        auto [prefix,tail]=h.split('@');
        auto [name,args]=tail.split('(');
        J bounds=nullptr;
        SMDiagnostic diagnostic;
        auto decl=parseAssemblyString((prefix+"@decl("+args).str(),diagnostic,context);
        if (auto *f=decl ? decl->getFunction("decl") : nullptr) {
          auto attrs=f->getAttributes();
          if (auto attr=attrs.getRetAttr(Attribute::Range); attr.isValid())
            bounds=interval(attr);
          for (auto &arg : f->args())
            if (arg.hasAttribute(Attribute::Range)) bounds=nullptr;
        }
        constrained[name.str()]=std::move(bounds);
      }
      if (!h.starts_with("define ") || !h.ends_with("{")) continue;
      S name=h.split('@').second.split('(').first;
      O *fn=defs.lookup(name);
      if (!fn && name.starts_with("$")) {
        fn=defs.lookup(("\""+name+"\"").str());
        if (fn) (*fn)["name"]=name.str();
      }
      if (!fn) continue;
      (*fn)["header"]=h.str();
      A body;
      StringMap<S> operands;
      Parts stores; size_t storeIndex=0;
      set<string> seen;
      bool ambiguous=false;
      for (++n;n<lines.size() && !lines[n].trim().starts_with("}");++n) {
        body.push_back(lines[n].str());
        int depth=0;
        S s=clean(lines[n],depth);
        S k=head(s);
        if (k.consume_back(":")) ambiguous |= !seen.insert(k.trim('"').str()).second;
        if (k=="store") stores.push_back(s);
        if (k.starts_with("%") && s.consume_front("=")) {
          s=s.trim();
          if (s.starts_with("icmp ") && s.contains("inttoptr")) operands[k]=s;
        }
      }
      if (ambiguous) out["ambiguous"]=true;
      (*fn)["body"]=std::move(body);
      for (auto &block : *fn->getArray("blocks")) {
        auto &b=*block.getAsArray();
        for (auto &item : *b[1].getAsArray()) {
          O &ins=*item.getAsObject();
          if (ins.getString("op")=="store" && storeIndex<stores.size()) {
            S spelling=stores[storeIndex++];
            if (spelling.contains(", ptr getelementptr ") &&
                !ins.getString("address")->starts_with("getelementptr")) ins["unresolved_address"]=true;
          }
          if (auto result=ins.getString("result"))
            if (S spelling=operands.lookup(*result); !spelling.empty()) {
              auto parsed=instruction(spelling);
              if (parsed.getString("op")=="icmp") {
                ins["lhs"]=parsed["lhs"]; ins["rhs"]=parsed["rhs"];
              }
            }
        }
      }
    }
    if (!nodes.empty()) {
      out["nodes"]=std::move(nodes); out["lists"]=std::move(lists);
    }
    out["constrained"]=std::move(constrained);
  }

  void describe(S text,O &out,bool native) {
    SmallVector<S> lines;
    text.split(lines,'\n');
    string prefix;
    for (S line : lines) {
      S s=line.trim();
      if (s.starts_with("!")) metadata(s);
      else if (s.starts_with("%") && s.contains(" = type ")) {
        auto [ref,body]=s.split(" = type ");
        named[ref.str()]=body.str();
      } else if (s.starts_with("declare ")) {
        O decl;
        resultType(s.split('@').first,decl);
        S name=s.split('@').second.split('(').first;
        if (s.contains("returns_twice")) twice=true;
        else singles.push_back(name.str());
        declarations[name.str()]=std::move(decl);
      } else if (!native && !s.empty() && !s.starts_with(";") && !s.starts_with("define ") &&
                 !s.starts_with("@") && prefix.size()<4096) {
        int depth=0;
        prefix+=clean(s,depth).str()+" ";
      }
    }
    if (!native) {
      Parts words=split(prefix);
      for (size_t j=0;j+1<words.size();++j) if (words[j]=="target") {
        S value=words[j+1];
        if (value.starts_with("datalayout") || value.starts_with("triple")) {
          S tail=S(value.begin(),prefix.data()+prefix.size()-value.begin());
          bool dl=tail.consume_front("datalayout");
          if (!dl) tail.consume_front("triple");
          tail=tail.trim();
          if (dl) layout=false;
          if (tail.consume_front("=")) {
            tail=tail.trim();
            if (tail.consume_front("\"")) {
              S spec=tail.split('"').first;
              if (!dl) triple=spec;
              else if (!spec.contains('\\')) layout=spec.str();
            }
          }
        }
      }
      out["layout"]=layout;
      out["triple"]=triple.str();
    }
    size_t index=0;
    for (size_t n=0;n<lines.size();++n) {
      S header=lines[n].trim();
      if (!header.starts_with("define ")) continue;
      O fn;
      unsigned slot=0;
      if (!native) {
        auto [pre,tail]=header.split('@');
        auto p=tail.starts_with("\"")?tail.find('"',1)+1:tail.find('(');
        if (p>=tail.size()) continue;
        fn["name"]=tail.take_front(p).str(); fn["ret"]=resultType(pre,fn).str();
        S params=tail.drop_front(p+1);
        int depth=1;
        size_t stop=0;
        for (;stop<params.size();++stop) {
          if (params[stop]=='(') ++depth;
          if (params[stop]==')' && !--depth) break;
        }
        A names,types;
        for (S param : split(params.take_front(stop),true)) {
          S t=takeType(param);
          types.push_back(t=="." || t=="..."?".":t.str());
          S name=bare(param);
          if (t=="...") names.push_back("");
          else if (name.starts_with("%")) {
            names.push_back(name.str());
            unsigned id;
            if (!name.drop_front().getAsInteger(10,id)) slot=id+1;
          } else names.push_back("%"+to_string(slot++));
        }
        fn["ptypes"]=std::move(types); fn["pnames"]=std::move(names);
        fn["btf_decl_tags"]=A{};
      }
      A body,bindings,blocks;
      O locations;
      vector<string> logical;
      int depth=0;
      for (++n;n<lines.size() && !lines[n].trim().starts_with("}");++n) {
        body.push_back(lines[n].str());
        int before=depth;
        S s=clean(lines[n],depth);
        if (s.empty()) continue;
        if (s.contains("dbg")) debug(s,bindings,locations);
        if (native || s.starts_with("#dbg_") || s.contains(" @llvm.dbg.value(") ||
            s.contains(" @llvm.dbg.declare(") || s.contains(" @llvm.dbg.assign(")) continue;
        if (s.starts_with("#") && !s.contains(",")) continue;
        if (!logical.empty() && (before>0 || s.starts_with(",") || s.starts_with("to label ") ||
            s.starts_with("unwind label ") || S(logical.back()).ends_with(",")))
          logical.back()+=" "+s.str();
        else logical.push_back(s.str());
      }
      if (!native) {
        if (n==lines.size()) {errs()<<"unterminated function\n"; exit(1);}
        bool ended=false;
        for (S s : logical) {
          S tail=s,label=head(tail);
          if (label.consume_back(":")) {
            label.consume_front("%");
            blocks.push_back(A{label.str(),A{}});
            unsigned id;
            if (!label.getAsInteger(10,id)) slot=id+1;
            ended=false; s=tail;
            if (s.empty()) continue;
          }
          if (blocks.empty() || ended) blocks.push_back(A{to_string(slot++),A{}});
          O ins=instruction(s);
          S op=*ins.getString("op");
          ended=oneOf(op,{"br","cbr","switch","ret","invoke","callbr","unreachable","resume"}) ||
                ins.get("targets") || s.starts_with("cleanupret ") || s.starts_with("catchret ");
          if (auto r=ins.getString("result")) {
            unsigned id;
            if (!r->drop_front().getAsInteger(10,id)) slot=id+1;
          } else if (oneOf(op,{"call","call_asm","invoke","callbr"})) {
            if (!s.contains(" void ")) ++slot;
          } else if (!ended && !oneOf(op,{"store","fence","extram"})) ins["result"]="%"+to_string(slot++);
          (*blocks.back().getAsArray())[1].getAsArray()->push_back(std::move(ins));
        }
        fn["blocks"]=std::move(blocks);
        functions.push_back(std::move(fn));
      }
      A &all=native?*out.getArray("functions"):functions;
      if (index>=all.size()) break;
      O &f=*all[index++].getAsObject();
      f["header"]=header.str(); f["body"]=std::move(body);
      f["bindings"]=std::move(bindings); f["locations"]=std::move(locations);
      f["parameters"]=header.split('@').second.split('(').second.rsplit(')').first.str();
      if (native) {
        O info;
        resultType(header.split('@').first,info);
        if (auto *a=info.getArray("ret_promises")) f["ret_promises"]=std::move(*a);
      }
    }
    if (!native) {
      out["functions"]=std::move(functions);
      out["single"]=std::move(singles); out["twice"]=twice;
      out["declarations"]=std::move(declarations);
    }
    out["nodes"]=std::move(nodes); out["lists"]=std::move(lists); out["types"]=std::move(named);
  }
};


// Optional replay lowering. Materialize address expressions at their use,
// and split a plain 128-bit copy only when every use is a plain store.
void expand(Module &m) {
  auto &dl=m.getDataLayout();
  if (m.getDataLayoutStr().empty() || dl.getPointerSizeInBits()!=64 ||
      dl.getIndexSizeInBits(0)!=64 || dl.isNonIntegralAddressSpace(0)) return;
  SmallVector<WeakTrackingVH> pending;
  for (auto &f : m) for (auto &block : f) for (auto &i : block) pending.emplace_back(&i);
  for (auto &handle : pending) {
    if (!handle) continue;
    auto &i=*cast<Instruction>(handle);
    IRBuilder<NoFolder> b(&i);
    auto *word=b.getInt64Ty();
    auto upper=[&](Value *ptr){return b.CreateGEP(b.getInt8Ty(),ptr,b.getInt64(8),"addr.upper");};
    if (auto *g=dyn_cast<GetElementPtrInst>(&i); g && g->isInBounds() &&
        g->getNumIndices()==1 && g->getType()->isPointerTy() && !g->getAddressSpace()) {
      auto *step=dyn_cast<ConstantInt>(g->getOperand(1));
      auto *base=g->getPointerOperand();
      if (!step || !step->getValue().isStrictlyPositive() || step->getBitWidth()>64 ||
          isa<Constant>(base) || !g->getSourceElementType()->isSized()) continue;
      APInt amount(64,0);
      if (!g->accumulateConstantOffset(dl,amount) || !amount.isStrictlyPositive()) continue;
      auto *address=g->clone();
      b.Insert(address,"addr.next");
      auto *lo=b.CreatePtrToInt(base,word,"addr.lo");
      auto *hi=b.CreatePtrToInt(address,word,"addr.hi");
      auto *ok=b.CreateICmpULT(lo,hi,"addr.ok");
      auto *choice=b.CreateSelect(ok,address,PoisonValue::get(g->getType()));
      choice->takeName(g);
      g->replaceAllUsesWith(choice);
      g->eraseFromParent();
      continue;
    }
    if (isa<LoadInst,StoreInst>(i) || i.getOpcode()==Instruction::Add || i.getOpcode()==Instruction::Sub) {
      unsigned k=isa<LoadInst>(i)?0:1;
      if (auto *ce=dyn_cast<ConstantExpr>(i.getOperand(k)); ce &&
          (ce->getOpcode()==Instruction::GetElementPtr || ce->getOpcode()==Instruction::PtrToInt))
        i.setOperand(k,b.Insert(ce->getAsInstruction(),"addr.const"));
    }
    if (!dl.isLittleEndian() || i.hasMetadataOtherThanDebugLoc()) continue;
    if (auto *l=dyn_cast<LoadInst>(&i); l && l->isSimple() && !l->getPointerAddressSpace()) {
      auto *t=dyn_cast<FixedVectorType>(l->getType());
      if (!t || !t->getElementType()->isIntegerTy() || dl.getTypeSizeInBits(t)!=128 ||
          l->use_empty() || !all_of(l->users(),[](User *u) {
            auto *s=dyn_cast<StoreInst>(u);
            return s && s->isSimple() && !s->getPointerAddressSpace() && !s->hasMetadataOtherThanDebugLoc();
          })) continue;
      auto *ptr=l->getPointerOperand();
      auto *a=b.CreateAlignedLoad(word,ptr,Align(1),"copy.lo");
      auto *z=b.CreateAlignedLoad(word,upper(ptr),Align(1),"copy.hi");
      while (!l->use_empty()) {
        auto *s=cast<StoreInst>(*l->user_begin());
        b.SetInsertPoint(s);
        ptr=s->getPointerOperand();
        b.CreateAlignedStore(a,ptr,Align(1));
        b.CreateAlignedStore(z,upper(ptr),Align(1));
        s->eraseFromParent();
      }
      l->eraseFromParent();
    } else if (auto *s=dyn_cast<StoreInst>(&i); s && s->isSimple() && !s->getPointerAddressSpace()) {
      auto *c=dyn_cast<ConstantDataVector>(s->getValueOperand());
      if (!c || !c->getElementType()->isIntegerTy(8) || c->getNumElements()>8 ||
          !isPowerOf2_32(c->getNumElements())) continue;
      uint64_t n=0;
      for (unsigned j=0;j<c->getNumElements();++j) n|=c->getElementAsInteger(j)<<(8*j);
      b.CreateAlignedStore(b.getIntN(8*c->getNumElements(),n),s->getPointerOperand(),Align(1));
      s->eraseFromParent();
    }
  }
}

} // namespace

int main(int argc, char **argv) {
  LLVMContext context;
  SMDiagnostic err;
  S path = argc>1 ? argv[1] : "-";
  S mode = argc>2 ? argv[2] : "";
  std::unique_ptr<Module> mod;
  std::unique_ptr<MemoryBuffer> buffer;
  S text;
  if (path!="-" && mode!="--instruction")
    mod=parseIRFile(path,err,context);
  if (!mod || mode=="--source") {
    auto input=MemoryBuffer::getFileOrSTDIN(path);
    if (!input) { errs()<<input.getError().message()<<"\\n"; return 1; }
    buffer=std::move(*input);
    text=buffer->getBuffer();
  }
  Fragments fragments;
  if (mode=="--instruction") {
    fragments.triple=argc>3?S(argv[3]):S();
    int depth=0;
    outs()<<J(fragments.instruction(Fragments::clean(text,depth)))<<"\n";
    return 0;
  }
  if (path=="-") mod=parseIR(buffer->getMemBufferRef(),err,context);
  O out;
  auto *bytes=reinterpret_cast<const unsigned char *>(text.data());
  bool binary=text.contains('\0') || (text.size()>=4 && isBitcode(bytes,bytes+text.size()));
  bool source=mode=="--source" && !binary;
  if (mod && source) {
    // LLVM can upgrade incomplete intrinsic declarations and fold constant
    // expressions. Preserve source constraints when the text API asks for them.
    for (auto &f : *mod) {
      if (f.isIntrinsic() && !text.contains(("@"+f.getName()+"(").str())) {
        mod.reset(); break;
      }
    }
  }
  if (!mod) {
    if (binary || (!source && mode!="--fragments")) {
      err.print("klean_ir_dump",errs()); return 1;
    }
    fragments.describe(text,out,false);
  } else {
    if (argc>3 && S(argv[3])=="--expand") expand(*mod);
    out=Reader(*mod).module();
    auto printed=render([&](raw_ostream &os){mod->print(os,nullptr);});
    fragments.describe(printed,out,true);
    if (source && argc==3) fragments.sourceInfo(text,out);
    if (out.get("ambiguous")) {
      out=O{};
      Fragments().describe(text,out,false);
    }
  }
  outs()<<J(std::move(out))<<"\n";
}
