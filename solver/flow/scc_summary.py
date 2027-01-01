"""Infer property-relative SCC summaries from a snapshot of Clang LLVM IR.

  klean-solve flow scc --linked executable --out-lean calls.lean --json calls.json
  klean-solve flow scc --work-dir ir --json graph.json --out-lean graph.lean
  klean-solve flow scc --dispatch --work-dir ir --json results.json --out-lean results.lean

The projected graph retains binding premises. The read_only and step_bound replays
check emitted SSA bodies with symbolic imports, including every member
of each immutable dispatch table. The separate --linked mode checks call
sites in the loaded ELF at link addresses, without any SSA assumptions.
Cached proposals are checked again on every hit.
"""
import argparse
from collections import defaultdict, deque
from contextlib import closing
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import tempfile

import indirect_targets as indirect
import summary
from cache import fingerprint
from summary import digest, extract

ROOT = Path(__file__).resolve().parents[2]
VERSION = "callgraph-3"


def ssa_body(fn, layout, edges):
    """Use the scalar emitter for both properties, retaining symbolic imports."""
    ops = {"add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "sdiv",
           "urem", "srem", "icmp", "select", "zext", "sext", "trunc", "gep", "load",
           "alloca", "phi", "freeze", "call", "extractvalue", "ptrtoint", "inttoptr", "store"}
    blocks = fn["blocks"]
    if not blocks or blocks[0][0] != "entry":
        return None
    for _, block in blocks:
        if not block or block[-1]["op"] not in ("ret", "br", "cbr", "switch", "unreachable"):
            return None
        if any(i["op"] not in ops or "site" in i for i in block[:-1]):
            return None
    # For pointer tables, the leading zero does not change the address.
    # Reuse the scalar emitter with the element stride from the module ABI.
    def lower(ins):
        if (ins["op"] == "gep" and not ins.get("addrspace")
                and re.fullmatch(r"\[\d+ x ptr\]", ins["elem"]) and len(ins["steps"]) == 2
                and ins["steps"][0][1] == "0" and ins["steps"][1][1].startswith("%")
                and layout.available and layout.index_bits == 64 and layout.pointers[0] == (64, 64)
                and 0 not in layout.non_integral):
            return dict(ins, steps=ins["steps"][1:], stride_bytes=layout.pointers[0][0] // 8)
        return ins

    if any(i.get("indirect") for _, _, i in extract.instructions(fn)):
        fn = dict(fn, blocks=[(label, list(map(lower, block))) for label, block in blocks])
    out = StringIO()
    extract.emit_lean_fn(out, fn)
    definition, marker, _ = out.getvalue().partition("\ndef asmSites_")
    if not marker or "Instr.extram " in definition:
        return None
    # The emitter narrows a register immediately before a narrow switch.
    cfg = []
    for label, block in fn["blocks"]:
        term = block[-1]
        extra = term["op"] == "switch" and term["v"].startswith("%") and int(term["ty"][1:]) < 64
        cfg.append((label, len(block) + int(extra), sorted(edges(term))))
    return definition, cfg


def tarjan(graph):
    """Iterative DFS, returning components in callee-first order."""
    number, low, stack, active = {}, {}, [], set()
    for root in graph:
        if root in number:
            continue
        work = [(root, None)]
        while work:
            v, edges = work[-1]
            if edges is None:
                number[v] = low[v] = len(number)
                stack.append(v)
                active.add(v)
                edges = iter(graph[v])
                work[-1] = (v, edges)
            for w in edges:
                if w not in number:
                    work.append((w, None))
                    break
                if w in active:
                    low[v] = min(low[v], number[w])
            else:
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[v])
                if low[v] == number[v]:
                    component = []
                    while True:
                        w = stack.pop()
                        active.remove(w)
                        component.append(w)
                        if w == v:
                            break
                    yield sorted(component)


def signature(head, args):
    """Compare the scalar ABI subset including extension attributes and CC."""
    head = re.sub(r"^(?:(?:dso_local|internal|private|hidden|protected)\s+)*", "", head)
    cc = re.match(r"(fastcc|coldcc|ccc)\s+", head)
    sig = [cc[1] if cc else "ccc"]
    head = head[cc.end():] if cc else head
    items = [head] + (extract.split_top(args) if args.strip() else [])
    for i, item in enumerate(items):
        item = item.strip()
        if re.search(r"\b(?:sret|byval|byref|inreg|nest|swiftself|swifterror|inalloca|preallocated)\b", item):
            return None
        ty = extract.strip_attrs(item) if not i else extract.read_ty(item, 0)[0]
        if not re.fullmatch(r"void|i\d+|ptr|float|double", ty):
            return None
        sig.append([ty, re.findall(r"\b(?:signext|zeroext)\b", item)])
    return sig


def call_info(fn, attrs):
    """Retain the call-site ABI and memory restriction lost by SSA lowering.
    Reject alignment ambiguity and unsupported multiline signatures."""
    calls = []
    for line in fn["body"]:
        m = re.match(rf"\s*(?:%{extract.SYMBOL}\s*=\s*)?(?:musttail |notail |tail )?"
                     r"(?:call|invoke|callbr)\s+(.*)", line)
        if not m:
            continue
        body = m[1]
        target = next((x for x in extract.CALL_TARGET.finditer(body) if x[1]), None)
        if not target or " asm " in body[:target.start()]:
            continue
        end = extract.closing_paren(body, target.end())
        if end is None:
            return []
        sig = signature(body[:target.start()].strip(), body[target.end():end])
        suffix = body[end+1:].split(",", 1)[0].strip()
        tail = re.sub(extract.QUOTED, "", attrs.get(suffix, suffix))
        readonly = bool(re.search(r"(?:^| )memory\((?:read|none)\)(?: |$)", tail))
        calls.append((target[1], sig, readonly))
    return calls


def scan(unit, path, owned, rules, ambiguous=frozenset(), text=None):
    text = path.read_text() if text is None else text
    # The forward solver also uses the shared scanner through reduced_product.
    # Keep its raw call inventory intact and specialize only this replay.
    import forward

    def prepare(fn, row, layout):
        imports, internal = [], []
        for site in row["sites"]:
            ins = fn["blocks"][site["block"]][1][site["index"]]
            if ins["op"] == "call" and ("checked" in ins or forward.intrinsic(ins)):
                internal.append({k: site[k] for k in ("operand", "block", "index")})
            else:
                imports.append(site)
        if internal:
            row["direct"] = sorted(set(row["direct"]) | {"result"})
        row.update(sites=imports, scalar_sites=internal, body=ssa_body(fn, layout, forward.edges))

    yield from scan_functions(unit, text, extract.iter_functions(text), owned, rules, ambiguous,
                              prepare=prepare)


def scan_functions(unit, text, functions, owned, rules, ambiguous=frozenset(), *, prepare=None):
    """Share a single parsed snapshot with clients that also need SSA bodies."""
    module = digest(text)
    data_layout = extract.DataLayout(text, {})
    layout = re.findall(r"^target (?:datalayout|triple) = .+$", text, re.M)
    tables = indirect.initializers(text, owned, ambiguous=ambiguous)
    attrs = dict(re.findall(r"^attributes (#\d+) = \{ (.*) \}$", text, re.M))
    for fn in functions:
        name = fn["name"]
        if not name:
            raise ValueError(f"unrecognized definition in {unit}")
        head, _, rest = fn["header"].partition("@" + name + "(")
        end = extract.closing_paren(rest, 0)
        abi = signature(head[7:].strip(), rest[:end]) if end is not None else None
        points = indirect.points_to(fn, tables)
        sites, direct = [], set()
        info = call_info(fn, attrs)
        if rules:
            try:
                actions, _ = summary.project(fn, rules, set())
                if any(a != "ret" for _, a in actions):
                    direct.add("resource")
            except ValueError:
                direct.add("resource")
        for b, (_, block) in enumerate(fn["blocks"]):
            for i, ins in enumerate(block):
                op = ins["op"]
                if op == "ret" and ins["v"] is not None:
                    direct.add("result")
                if op in ("store", "atomicrmw", "cmpxchg"):
                    direct.add("write")
                if op in ("extram", "va_arg") or "site" in ins:
                    direct.update(("result", "write", "resource"))
                if op not in ("call", "callbr", "invoke") or "site" in ins:
                    continue
                target = (points.get((b, i)) if ins["indirect"] else
                          indirect.Targets(frozenset([ins["callee"]])))
                sites.append(dict(block=b, index=i, operand=ins["operand"], indirect=ins["indirect"],
                                  args=ins["args"], target=target))
        if len(info) != len(sites) or any(s["operand"] != c[0] for s, c in zip(sites, info)):
            info = [(None, None, False)] * len(sites)
        for site, (_, sig, readonly) in zip(sites, info):
            site.update(signature=[layout, sig] if sig else None, readonly=readonly)
        row = dict(unit=unit, name=name, implementation=digest([unit, module, fn["header"]]),
                   local=bool(re.match(r"define (?:private|internal) ", head)),
                   abi=[layout, abi] if abi else None, direct=sorted(direct), sites=sites)
        if prepare:
            prepare(fn, row, data_layout)
        yield row


def resolve(rows, rules, frames):
    """Local linkage wins. A unique definition and matching ABI are necessary
    even for direct calls. Actual linkage remains in the binding premise."""
    public, local, abis = defaultdict(list), {}, {}
    for i, row in enumerate(rows):
        key = row["unit"], row["name"]
        if key in local:
            raise ValueError(f"duplicate definition: {key}")
        local[key] = i
        if not row["local"]:
            public[row["name"]].append(i)
        row["abi_id"] = abis.setdefault(digest(row["abi"]), len(abis))

    graph = {}
    unused = set(frames)
    for i, row in enumerate(rows):
        edges = set()
        for site in row["sites"]:
            proposal = site.pop("target")
            sig = site.pop("signature")
            resolved = {}
            if proposal and sig:
                for name in proposal.initial | proposal.updates:
                    idx = local.get((row["unit"], name))
                    if idx is None or not rows[idx]["local"]:
                        if len(public[name]) != 1:
                            break
                        idx = public[name][0]
                    if rows[idx]["abi"] != sig:
                        break
                    resolved[name] = idx
                else:
                    ids = sorted(set(resolved.values()))
                    site.update(targets=ids, abi=abis[digest(sig)], needs_ownership=proposal.needs_ownership,
                                initial=sorted(resolved[n] for n in proposal.initial),
                                updates=sorted(resolved[n] for n in proposal.updates))
                    edges.update(ids)
                    if any(("calls", n) in rules for n in resolved):
                        row["direct"] = sorted(set(row["direct"]) | {"resource"})
                    continue
            site["targets"] = []
            # Narrowing creates an ExternalsBound premise at this exact
            # implementation and instruction. No contract is discharged here.
            key = f'{row["implementation"]}:{site["block"]}:{site["index"]}'
            fallback = ["result"]
            for effect in ("write", "resource"):
                obligation = f"{key}:{effect}"
                if obligation in frames:
                    unused.discard(obligation)
                elif effect != "write" or not site["readonly"]:
                    fallback.append(effect)
            site["fallback"] = fallback
        graph[i] = sorted(edges)
    if unused:
        raise ValueError(f"unmatched external frame obligation: {min(unused)}")
    return graph


def infer(rows, graph, version, db):
    """All members share the union at the least fixpoint of a may analysis.
    Include the complete transitive dependency identity in each cache key."""
    components = []
    hits = 0
    for rank, members in enumerate(tarjan(graph)):
        inside = set(members)
        deps = sorted({rows[j]["rank"] for i in members for j in graph[i] if j not in inside})
        key = digest([version, [rows[i] for i in members], [components[d]["key"] for d in deps]])
        cached = db.execute("SELECT effects FROM summaries WHERE id=?", (key,)).fetchone()
        if cached:
            effects = json.loads(cached[0])
            hits += 1
        else:
            joined = set()
            for i in members:
                joined.update(rows[i]["direct"])
                for site in rows[i]["sites"]:
                    joined.update(site.get("fallback", []))
            for d in deps:
                joined.update(components[d]["effects"])
            effects = sorted(joined)
        for i in members:
            rows[i].update(rank=rank, effects=effects)
        components.append(dict(members=members, dependencies=deps, effects=effects, key=key,
                               recursive=len(members) > 1 or members[0] in graph[members[0]]))
    return components, hits


def read_only_plan(rows, components, definitions):
    """Reject a whole SCC on any missing body, open import or unproved dependency.
    A projected frame (including memory attributes) cannot supply an implementation.
    """
    closed = set()
    for component in components:
        members = component["members"]
        if "write" in component["effects"] or any(i not in definitions for i in members):
            continue
        inside = set(members)
        if all(s["targets"] and not s["needs_ownership"] and
               all(j in closed or j in inside for j in s["targets"])
               for i in members for s in rows[i]["sites"]):
            closed.update(inside)
    return sorted(closed)


def rank_blocks(cfg, sites, plans):
    """Longest path including all nested invocations, one pop per call."""
    labels = [b for b, _, _ in cfg]
    lengths = {b: n for b, n, _ in cfg}
    if len(lengths) != len(labels):
        return None
    for site in sites:
        if not site["targets"] or site["needs_ownership"] or not all(j in plans for j in site["targets"]):
            return None
        # The original instruction already pays for entry.
        lengths[labels[site["block"]]] += 1 + max(plans[j][1] for j in site["targets"])
    pending, incoming, degree = deque(), defaultdict(list), {}
    for b, _, targets in cfg:
        degree[b] = len(targets)
        if not targets:
            pending.append(b)
        for dst in targets:
            incoming[dst].append(b)
    credit = dict.fromkeys(labels, 0)
    seen = 0
    while pending:
        b = pending.popleft()
        seen += 1
        for src in incoming[b]:
            credit[src] = max(credit[src], lengths[b] + credit[b])
            degree[src] -= 1
            if not degree[src]:
                pending.append(src)
    if seen != len(labels):
        return None
    return [(b, n) for b, n in credit.items() if n], lengths["entry"] + credit["entry"]


def step_plan(rows, components, cfgs):
    plans = {}
    for component in components:
        if component["recursive"]:
            continue
        i = component["members"][0]
        if i in cfgs and (plan := rank_blocks(cfgs[i], rows[i]["sites"], plans)):
            plans[i] = plan
    return plans


def discharged(rows, indices):
    closed = set(indices)
    return [(i, s) for i, r in enumerate(rows) for s in r["sites"] if s["targets"]
            and not s["needs_ownership"] and all(j in closed for j in s["targets"])]


def baseline(row, key):
    return not row["sites"] and (key == "step_bound" or not row["scalar_sites"])


def coverage(rows, components, indices, uses, plans=None):
    key, title, ns = (("step_bound", "selected CPU step bound", "Budget") if plans is not None
                      else ("read_only", "per-CPU write exclusion", "ReadOnly"))
    closed = set(indices)
    for _, site in uses:
        site[key + "_discharged"] = True
    before = sum(baseline(rows[i], key) for i in indices)
    depth = {}
    for rank, component in enumerate(components):
        if component["members"][0] in closed:
            depth[rank] = 1 + max((depth[d] for d in component["dependencies"]), default=0)
    for i in indices:
        rows[i][key] = dict(residual=[], baseline=baseline(rows[i], key))
        if plans is not None:
            rows[i][key].update(ranks=plans[i][0], limit=plans[i][1])
    return dict(property=title + " on emitted SSA with symbolic imports",
                machine="Solver.CallGraph.ReadOnly.machine", theorem=f"Solver.CallGraph.{ns}.verified",
                before=dict(ClosedForProperty=before, discharged_sites=0),
                after=dict(Extracted=len(rows), LocallyCertified=len(closed),
                           ConditionallyMachineVerified=len(closed), ClosedForProperty=len(closed),
                           discharged_sites=len(uses), indirect_sites=sum(s["indirect"] for _, s in uses),
                           sites_in_closed_callers=sum(i in closed for i, _ in uses),
                           callers_with_imports=sum(bool(rows[i]["sites"]) for i in indices),
                           indirect_in_closed_callers=sum(i in closed and s["indirect"] for i, s in uses),
                           longest_component_chain=max(depth.values(), default=0),
                           recursive_components=sum(c["recursive"] and c["members"][0] in closed
                                                    for c in components)))


def render_property(rows, indices, uses, plans=None):
    """Share the program partition, leaf comparison and site audits."""
    import forward

    bounded = plans is not None
    key, ns, ty = (("step_bound", "Budget", "Code") if bounded
                   else ("read_only", "ReadOnly", "Image"))
    if not indices:
        return ""
    lines = [f"namespace Replay{ns}"]
    before = [i for i in indices if baseline(rows[i], key)]
    for i in before:
        name = f'Input{i}.fn_{extract.lean_symbol(rows[i]["name"])}'
        if bounded:
            lines.append(forward.statement(i, name, "StepBound", plans[i]))
        else:
            lines.append(f"theorem cert_{i} : Solver.EndToEnd.ReadOnly.Verified {name} :=\n"
                         "  Solver.EndToEnd.ReadOnly.verified (by decide +kernel)")

    def leaf(i):
        row = rows[i]
        name = f'Input{i}.fn_{extract.lean_symbol(row["name"])}'
        links = {}
        for s in row["sites"]:
            if links.setdefault(s["operand"], s["initial"]) != s["initial"]:
                raise ValueError("ambiguous SSA import")
        imports = ", ".join(f"({json.dumps(k)}, {v})" for k, v in links.items())
        body = f'⟨0x{row["implementation"]}, {name}, [{imports}]⟩'
        if bounded:
            ranks, limit = plans[i]
            body = f"⟨{body}, {forward.pairs(ranks)}, {limit}⟩"
        return f"(.leaf {i} {body})"

    proofs = []

    def tree(lo, hi):
        if hi - lo == 1:
            return leaf(indices[lo])
        mid = (lo + hi) // 2
        return f"(.fork {indices[mid]} {tree(lo, mid)}\n{tree(mid, hi)})"

    def split(lo, hi):
        if hi - lo <= 32:
            lines.append(f"def code{lo} : {ns}.{ty} := {tree(lo, hi)}")
            proofs.append(f"theorem checked{lo} : {ns}.checkPart graph program code{lo} = true "
                          ":= by decide +kernel")
            return f"code{lo}", f"checked{lo}"
        mid = (lo + hi) // 2
        a, ha = split(lo, mid)
        b, hb = split(mid, hi)
        return (f"(.fork {indices[mid]} {a} {b})",
                f"({ns}.combine {indices[mid]} {ha} {hb})")

    program, proof = split(0, len(indices))
    term = (f"Budget.verified {proof}" if bounded else
            f"ReadOnly.verified graphOK {proof} (by decide +kernel)")
    lines.extend([f"def program : {ns}.{ty} := {program}", *proofs,
                  f"theorem closed : {ns}.Verified program := {term}"])
    audits = ["``closed"]
    for offset in range(0, len(uses), 64):
        entries = ", ".join(f'⟨{i}, {s["initial"]}⟩' for i, s in uses[offset:offset+64])
        lines.append(f"def uses{offset} : List ReadOnly.Use := [{entries}]\n"
                     f"theorem sites{offset} : {ns}.Discharged program uses{offset} :=\n"
                     f"  {ns}.discharge (g := graph) closed (by decide +kernel)")
        audits.append(f"``sites{offset}")
    lines.append("run_meta do\n  let env ← Lean.getEnv\n"
                 f"  unless (Klean.badAxiomsOf env [{', '.join(audits)}]).isEmpty do\n"
                 '    throwError "SSA audit failed"')
    if before:
        lines.append(f"  for i in ({before} : List Nat) do\n"
                     f'    unless Klean.constantOk env (Lean.Name.str (Lean.Name.mkSimple "Replay{ns}") s!"cert_{{i}}") do\n'
                     '      throwError "leaf audit failed"')
    lines.append(f"end Replay{ns}")
    return "\n".join(lines)


def result_scan(loaded, owned, rules, ambiguous):
    """Keep the exact same parsed SSA snapshot for linkage and return proofs."""
    functions, rows = [], []
    for unit, _, text in loaded:
        parsed = list(extract.iter_functions(text))
        rows.extend(scan_functions(unit, text, parsed, owned, rules, ambiguous))
        for fn in parsed:
            del fn["header"], fn["body"]
        functions.extend(parsed)
    return functions, rows


def result_bindings(rows):
    """The effect interface has a single name per direct import. Two
    occurrences with different ABIs cannot share a result guarantee."""
    bindings, edges = [], {}
    for i, row in enumerate(rows):
        names = {}
        for site in row["sites"]:
            if site["indirect"]:
                continue
            name = site["operand"][1:]
            ids = site["targets"]
            dst = ids[0] if len(ids) == 1 else None
            names[name] = dst if names.get(name, dst) == dst else None
        bindings.append(names)
        edges[i] = sorted({j for j in names.values() if j is not None})
    return bindings, edges


def result_plan(functions, rows):
    """Find direct dependencies bottom up, then require every alternative at
    each result-consuming site. Keep selector safety and returns independent."""
    import reduced_product as rp

    bindings, edges = result_bindings(rows)
    posts, plans, ranks = rp.analyze(functions, bindings, edges)
    consumers = []
    selectors = {}
    for i, (fn, row) in enumerate(zip(functions, rows, strict=True)):
        if any(ins["op"] in ("cbr", "switch") for _, _, ins in extract.instructions(fn)):
            proof = rp.dispatch(i, functions, bindings, posts, plans)
            if proof:
                selectors[i] = proof
        for site in row["sites"]:
            ins = fn["blocks"][site["block"]][1][site["index"]]
            if (ins["op"] == "call" and ins.get("result") and "checked" not in ins
                    and site["targets"] and all(posts[j] is not None for j in site["targets"])):
                consumers.append((i, site))

    returns = {}
    for i in sorted({j for _, site in consumers for j in site["targets"]}):
        if not re.fullmatch(r"ptr|i[1-9]\d*", functions[i]["ret"]):
            continue
        selected = rp.closure(i, plans[i], functions, bindings, plans)
        if selected:
            returns[i] = rp.compact(functions, selected)
    uses = [(i, s) for i, s in consumers if all(j in returns for j in s["targets"])]
    linked = {}
    routes = defaultdict(dict)
    for i, site in uses:
        if (site["indirect"] and not site["needs_ownership"] and site["operand"].startswith("%")
                and i not in selectors):
            routes[i][site["operand"]] = site
    for i, imports in routes.items():
        fn = functions[i]
        if not any(ins["op"] in ("cbr", "switch") for _, _, ins in extract.instructions(fn)):
            continue
        # One SSA register can occur at several sites. All must agree, including
        # unresolved occurrences. The checker rewrites the original body itself.
        if any(s["targets"] != imports[s["operand"]]["targets"] or s.get("needs_ownership")
               for s in rows[i]["sites"] if s["operand"] in imports):
            continue

        def substitute(ins):
            if ins["op"] == "call" and ins["operand"] in imports:
                return dict(ins, callee="#indirect.result", indirect=False)
            return ins

        linked_fn = dict(fn, blocks=[(label, list(map(substitute, block))) for label, block in fn["blocks"]])
        cuts = rp.infer(linked_fn, {"#indirect.result": rp.WORD})
        if cuts is not None:
            linked[i] = (imports, cuts)
    for i in selectors.keys() | returns.keys() | linked.keys():
        rows[i]["definition_sha256"] = sha256(rp.declaration(functions[i]).encode()).hexdigest()
    return ranks, selectors, returns, uses, linked


def render_results(functions, rows, ranks, selectors, returns, uses, linked):
    import reduced_product as rp

    chunks, lines, audits = [], [], []

    def flush():
        if not audits:
            return
        for j in range(0, len(audits), 128):
            lines.append("run_meta do\n  let env ← Lean.getEnv\n"
                         f"  unless (Klean.badAxiomsOf env [{', '.join(audits[j:j+128])}]).isEmpty do\n"
                         '    throwError "return summary audit failed"')
        chunks.append("namespace ResultReplay\n" + "\n".join(lines) + "\nend ResultReplay")
        lines.clear()
        audits.clear()

    def record(name):
        audits.append(f"``{name}")
        if len(audits) >= 64 or sum(map(len, lines)) >= 750_000:
            flush()

    for i, selected in selectors.items():
        decls, names = rp.table(f"S{i}", functions, selected, ranks)
        lines.append(decls)
        lines.append(f"theorem selector{i} : Returns.Stable {names[0]}.fn [{', '.join(names)}] :=\n"
                     "  Returns.stable (by decide +kernel)")
        record(f"selector{i}")
    flush()
    first_result = len(chunks)
    for i, selected in returns.items():
        decls, names = rp.table(f"R{i}", functions, selected, ranks)
        lines.append(decls)
        lines.append(f"def body{i} : Returns.Body := ⟨{i}, 0x{rows[i]['implementation']}, "
                     f"{{ {names[0]} with selectors := false }}, [{', '.join(names[1:])}]⟩\n"
                     f"theorem result{i} : Returns.Verified graph body{i} :=\n"
                     "  Returns.verified (by decide +kernel)")
        record(f"result{i}")
    flush()
    first_use = len(chunks)
    groups = {}
    for i, site in uses:
        ids = site["targets"]
        slots = f'⟨{site["initial"]}, {site["updates"]}, {ids}⟩'
        key = (i, site["abi"], slots)
        if key in groups:
            continue
        k = groups[key] = len(groups)
        bodies = ", ".join(f"⟨body{j}, result{j}⟩" for j in ids)
        lines.append(f"def group{k} : Returns.Group graph := ⟨{i}, {site['abi']}, {slots}, [{bodies}]⟩\n"
                     f"theorem supplies{k} : Returns.Supplies group{k} :=\n"
                     "  Returns.supplies (by decide +kernel)")
        audits.append(f"``supplies{k}")
    for i, (imports, cuts) in linked.items():
        routes = []
        for operand, site in imports.items():
            slots = f'⟨{site["initial"]}, {site["updates"]}, {site["targets"]}⟩'
            k = groups[i, site["abi"], slots]
            routes.append(f"⟨{json.dumps(operand[1:])}, group{k}, supplies{k}⟩")
        fn = functions[i]
        name = f"Indirect{i}.fn_{extract.lean_symbol(fn['name'])}"
        lines.append(f"namespace Indirect{i}\n{rp.declaration(fn)}end Indirect{i}\n"
                     f"def routes{i} : List (Returns.Route graph) := [{', '.join(routes)}]\n"
                     f"theorem routed{i} : Returns.Linked routes{i} {name} {rp.certificate(cuts)} :=\n"
                     "  Returns.linked (by decide +kernel)")
        audits.append(f"``routed{i}")
    flush()
    return chunks, range(first_result, first_use)


def replay_results(header, chunks, results):
    """Replay the graph once. Only result proofs must be imported by later
    site proofs. A fresh module directory prevents reuse across snapshots."""
    prelude = ("open Solver.CallGraph Klean.Llvm\n"
               "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temp:
        directory = Path(temp)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [temp, env.get("LEAN_PATH")]))

        def check(name, code, export):
            path = directory / f"{name}.lean"
            path.write_text(code)
            cmd = ["lake", "env", "lean", "-j2", "-DwarningAsError=true", "-R", temp]
            if export:
                cmd.extend(["-o", str(path.with_suffix(".olean"))])
            subprocess.run([*cmd, str(path)], cwd=ROOT, env=env, check=True)

        check("ResultGraph", header, True)
        imports = "import ResultGraph\n"
        for i, chunk in enumerate(chunks):
            name = f"ReturnPart{i}"
            deps = imports if i >= results.stop else "import ResultGraph\n"
            check(name, deps + prelude + chunk, i in results)
            if i in results:
                imports += f"import {name}\n"


def result_coverage(rows, ranks, selectors, returns, uses, linked):
    for i, (imports, _) in linked.items():
        rows[i]["symbolic_dispatch"] = dict(imports=list(imports), residual=[])
    for i, plan in selectors.items():
        rows[i]["dispatch"] = dict(dependencies=list(plan)[1:], residual=[])
    for i, plan in returns.items():
        post = plan[i].post
        rows[i]["defined_return"] = dict(dependencies=list(plan)[1:], rank=ranks[i],
                                         lower=post.lo, upper=post.hi)
    for _, site in uses:
        site["defined_result"] = "requires_ownership" if site["needs_ownership"] else "symbolic"
    return dict(symbolic_dispatch=dict(property="defined selectors with symbolic table imports",
                                       theorem="Solver.CallGraph.Returns.linked",
                                       additional_callers=len(linked)),
                dispatch=dict(property="defined SSA selectors under poison refinement",
                              theorem="Solver.CallGraph.Returns.stable",
                              Extracted=len(rows), LocallyCertified=len(selectors),
                              ConditionallyMachineVerified=len(selectors), ClosedForProperty=len(selectors),
                              using_summaries=sum(bool(plan[i].dependencies) for i, plan in selectors.items())),
                defined_return=dict(property="successful SSA returns of referenced scalar implementations",
                                    theorem="Solver.CallGraph.Returns.verified",
                                    LocallyCertified=len(returns),
                                    using_summaries=sum(bool(plan[i].dependencies) for i, plan in returns.items()),
                                    symbolic_sites=sum(not s["needs_ownership"] for _, s in uses),
                                    indirect_sites=sum(s["indirect"] and not s["needs_ownership"] for _, s in uses),
                                    ownership_sites=sum(s["needs_ownership"] for _, s in uses)))


def replay(args, db, components, code, parts=None):
    if not args.propose_only:
        if parts is not None:
            replay_results(*parts)
        else:
            subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                           input=code, text=True, cwd=ROOT, check=True)
        with db:
            db.executemany("INSERT OR REPLACE INTO summaries VALUES (?, ?)",
                           [(c["key"], json.dumps(c["effects"])) for c in components])


def write_report(args, stats, version, components, rows):
    args.json.write_text(json.dumps(dict(stats=stats, version=version, components=components,
                                         required_frames=args.require_frame, owned=args.owned, rows=rows), indent=1))


def dispatch_main(ap, args, paths, rules):
    import reduced_product as rp

    loaded = [(unit, path, path.read_text()) for unit, path in paths]
    ambiguous = indirect.ambiguous_globals(text for _, _, text in loaded)
    functions, rows = result_scan(loaded, set(args.owned), rules, ambiguous)
    del loaded
    if not rows:
        ap.error("no definitions in input")
    for row in rows:
        row.pop("definition", None)
    try:
        graph = resolve(rows, rules, set(args.require_frame))
    except ValueError as err:
        ap.error(str(err))
    sources = [__file__, rp.__file__, indirect.__file__, summary.__file__, extract.__file__,
               summary.flow.__file__, ROOT / "lean-toolchain", ROOT / "lake-manifest.json",
               ROOT / "solver/Solver/EndToEnd/SSA.lean", ROOT / "solver/Solver/EndToEnd/Dispatch.lean",
               *sorted((ROOT / "solver/Solver/Llvm").glob("*.lean")),
               *sorted((ROOT / "solver/Solver/Core").glob("*.lean")),
               *sorted((ROOT / "solver/Solver/CallGraph").glob("*.lean"))]
    if args.pack:
        sources.append(args.pack)
    version = digest([VERSION, "dispatch", fingerprint(sources), sorted(args.owned), sorted(args.require_frame)])
    with closing(sqlite3.connect(args.cache or ":memory:")) as db:
        db.execute("CREATE TABLE IF NOT EXISTS summaries (id TEXT PRIMARY KEY, effects TEXT NOT NULL)")
        components, hits = infer(rows, graph, version, db)
        results = result_plan(functions, rows)
        header = "import Solver.CallGraph.Returns\n" + render(rows)
        chunks, exports = render_results(functions, rows, *results)
        code = "\n".join([header, "open Klean.Llvm", *chunks])
        if args.out_lean:
            args.out_lean.write_text(code)
        replay(args, db, components, code, (header, chunks, exports) if len(chunks) > 1 else None)
    stats = dict(functions=len(rows), components=len(components), cache_hits=hits,
                 recursive=sum(c["recursive"] for c in components), replayed=not args.propose_only)
    if not args.propose_only:
        stats.update(result_coverage(rows, *results))
    if args.json:
        write_report(args, stats, version, components, rows)
    print(json.dumps(stats))


def render(rows):
    def effects(names):
        if not set(names) <= {"write", "resource", "result"}:
            raise ValueError("unknown cached effect")
        return "[" + ", ".join("." + name for name in names) + "]"

    def call(site):
        if not site["targets"]:
            flags = [str(e in site["fallback"]).lower() for e in ("write", "resource")]
            return ".unknown " + " ".join(flags)
        if not site["indirect"]:
            return f'singletonSite {site["abi"]} {site["targets"][0]}'
        return (f'.known {site["abi"]} ⟨{site["initial"]}, {site["updates"]}, '
                f'{site["targets"]}⟩')

    def body(row):
        # The checker uses site membership, so repeated identical effects
        # need only one witness. The JSON inventory keeps every occurrence.
        sites = ", ".join(dict.fromkeys(map(call, row["sites"])))
        return (f'⟨0x{row["implementation"]}, {row["rank"]}, {row["abi_id"]}, {effects(row["direct"])}, '
                f'[{sites}], {effects(row["effects"])}⟩')

    def tree(lo, hi):
        if hi - lo == 1:
            return f"(.leaf {lo} {body(rows[lo])})"
        mid = (lo + hi) // 2
        return f"(.fork {mid} {tree(lo, mid)}\n{tree(mid, hi)})"

    parts, proofs = [], []

    def split(lo, hi):
        if hi - lo <= 128:
            parts.append(f"def part{lo} : Graph := {tree(lo, hi)}")
            proofs.append(f"theorem pass{lo} : checkPart graph part{lo} = true := by decide +kernel")
            return f"part{lo}", f"pass{lo}"
        mid = (lo + hi) // 2
        a, ha = split(lo, mid)
        b, hb = split(mid, hi)
        return f"(.fork {mid} {a} {b})", f"(combine {mid} {ha} {hb})"

    graph, proof = split(0, len(rows))
    return "\n".join(["""import Solver.CallGraph.Budget
import Solver.AxiomGate
open Solver.CallGraph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def singletonSite (abi j : Nat) : Site := .known abi ⟨[j], [], [j]⟩
""", *parts, f"def graph : Graph := {graph}", *proofs,
        f"theorem graphOK : check graph = true := {proof}",
        "theorem replay : Verified graph := verified graphOK", """
run_meta do
  unless Klean.constantOk (← Lean.getEnv) ``replay do
    throwError "call graph audit failed"
"""])


def linked_plan(calls, edges, decoded, indexed):
    """Compute ranks and stack peaks on the reachable instruction graph.
    A call needs a summary for both its target and the resumed caller.
    A cycle with positive stack growth has no finite peak in this domain.
    """
    graph = {}
    todo = [c[1] for c in calls.values() if c]
    todo.extend(dst for _, slots, _ in indexed.values() for _, dst in slots)
    while todo:
        pc = todo.pop()
        if pc not in graph:
            graph[pc] = edges.get(pc, ())
            todo.extend(graph[pc])
    marks, cycles = {}, set()
    for rank, component in enumerate(tarjan(graph)):
        group = set(component)
        if any(pc not in edges or (pc in calls and edges[pc][1] in group) for pc in group):
            continue
        deps = [(dst, 8 if pc in calls and i == 1 else 0)
                for pc in group for i, dst in enumerate(edges[pc]) if dst not in group]
        if any(dst not in marks for dst, _ in deps):
            continue
        depth = max((marks[dst][1] + push for dst, push in deps), default=0)
        if len(group) > 1 or component[0] in graph[component[0]]:
            cycles.update(group)
        for pc in component:
            marks[pc] = rank, depth
    plans = {}
    for site, call in calls.items():
        if site in indexed:
            after, slots, data = indexed[site]
            targets = sorted({dst for _, dst in slots})
        elif call:
            after, dst, slot, data = call
            slots = [] if slot is None else [(slot, dst)]
            targets = [dst]
        else:
            continue
        if after not in decoded:
            continue
        nodes = set()
        if all(dst in marks for dst in targets):
            for dst in targets:
                if dst not in plans:
                    seen, todo = set(), [dst]
                    while todo:
                        pc = todo.pop()
                        if pc not in seen:
                            seen.add(pc)
                            todo.extend(edges[pc])
                    plans[dst] = seen
                nodes.update(plans[dst])
        complete = bool(nodes) and site not in nodes and after not in nodes
        if not complete:
            # Keep the entry proof for a checked table. Do not use it to
            # discharge a return path or silently drop a difficult target.
            if not slots or after in targets or site in targets:
                continue
            nodes = set()
        depth = max(marks[dst][1] for dst in targets) if complete else 0
        yield dict(site=site, continuation=after, targets=targets, slots=slots, data=data,
                   stack_bytes=8+depth, cyclic=complete and bool(cycles & nodes),
                   through_return=complete, requires_selector=site in indexed,
                   nodes=[(pc, *marks[pc]) for pc in sorted(nodes)])


def linked_replay(lines, text, plans, chunk):
    def render(plan):
        pc = plan["site"]
        rows = ", ".join(f"({a}, {rank}, {depth}, {chunk(a)})" for a, rank, depth in plan["nodes"])
        selector = str(plan["requires_selector"]).lower()
        return (f"⟨{pc}, {chunk(pc)}, {chunk(plan['continuation'])}, {plan['slots']}, {plan['targets']}, "
                f"{plan['stack_bytes']}, [{rows}], {selector}⟩")

    lines.insert(0, "import Solver.CallGraph.Linked")
    lines.append("open Solver.CallGraph.Linked")
    groups = defaultdict(list)
    for plan in plans:
        groups[plan["data"], str(plan["through_return"]).lower()].append(plan)
    batch = 0
    for (data, mode), rows in groups.items():
        for start in range(0, len(rows), 16):
            part = rows[start:start+16]
            cert = f"calls{batch}"
            for plan in part:
                plan["theorem"] = cert
            vals = ",\n  ".join(map(render, part))
            lines += [f"def cuts{batch} : List Call := [\n  {vals}]",
                      f"theorem {cert} : ∀ r ∈ cuts{batch}, Solver.CallGraph.Linked.Receipt binary image r {mode} :=",
                      f"  Solver.CallGraph.Linked.batch {mode} parsed ok{text} mem{text} ok{data} mem{data} (by decide +kernel)",
                      f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{cert} do "
                      'throwError "linked call audit failed"']
            batch += 1
    return "\n".join(lines) + "\n"


def linked_main(ap, args):
    if args.pack or args.dispatch or args.owned or args.require_frame or args.cache or getattr(args, "memory", False):
        ap.error("--linked consumes ELF bytes only")
    sys.path.insert(0, str(ROOT))
    from solver.isa import pointers

    path = args.linked.resolve()
    raw = path.read_bytes()
    loads, lines = pointers.header(raw, path)
    text, decoded, calls, edges, chunk, indexed = indirect.linked_graph(path, raw, loads, ROOT)
    base, _, length, _ = loads[text]
    proposals = [r for r in linked_plan(calls, edges, decoded, indexed)
                 if all(base <= pc < base + length for pc in r["targets"])]
    proposals.sort(key=lambda r: (not r["slots"], not r["through_return"], -r["stack_bytes"], not r["cyclic"], r["site"]))
    plans = proposals[:args.max_sites]
    code = linked_replay(lines, text, plans, chunk)
    if args.out_lean:
        args.out_lean.write_text(code)
    if not args.propose_only:
        subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                       input=code, text=True, cwd=ROOT, check=True)
    if raw != path.read_bytes():
        raise ValueError("ELF changed during replay")
    stats = dict(property="sequential call prefixes through the saved continuation at link addresses",
                 sha256=sha256(raw).hexdigest(), Extracted=len(calls), proposed=len(proposals),
                 selected=len(plans), replayed=not args.propose_only)
    if not args.propose_only:
        verified = [r for r in plans if r["through_return"]]
        closed = [r for r in verified if not r["requires_selector"]]
        stats.update(LocallyCertified=len(verified), ConditionallyMachineVerified=len(verified),
                     ClosedForProperty=len(closed), indirect=sum(bool(r["slots"]) for r in closed),
                     nested=sum(r["stack_bytes"] > 8 for r in closed), cyclic=sum(r["cyclic"] for r in closed),
                     entry_only=len(plans)-len(verified),
                     indexed_with_selector_premise=sum(r["requires_selector"] for r in plans))
    if args.json:
        args.json.write_text(json.dumps(dict(stats=stats, calls=plans), indent=1))
    print(json.dumps(stats))


def main():
    import forward

    ap = argparse.ArgumentParser(description=__doc__)
    inputs = ap.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--linked", type=Path, help="replay linked x86-64 call sites in .text")
    ap.add_argument("--max-sites", type=int, help="limit linked replay, prioritizing indirect and nested calls")
    inputs.add_argument("--work-dir", type=Path, help="snapshot of .ll translation units")
    inputs.add_argument("--ir", type=Path, help="one .ll translation unit")
    ap.add_argument("--pack", type=Path)
    ap.add_argument("--dispatch", action="store_true",
                    help="replay scalar return summaries and selector proofs on emitted SSA")
    ap.add_argument("--owned", action="append", default=[], help="mutable global with ownership obligation")
    ap.add_argument("--require-frame", action="append", default=[],
                    metavar="IMPLEMENTATION:BLOCK:INDEX:EFFECT",
                    help="require an external resource or write frame as a theorem premise "
                         "at an unresolved site identified by --json")
    ap.add_argument("--cache", type=Path, help="SQLite summary cache")
    ap.add_argument("--json", type=Path)
    ap.add_argument("--out-lean", type=Path)
    ap.add_argument("--propose-only", action="store_true", help="skip replay and cache writes")
    args = ap.parse_args()
    if args.max_sites is not None and (not args.linked or args.max_sites < 1):
        ap.error("--max-sites expects a positive count and --linked")
    if args.linked:
        return linked_main(ap, args)
    paths = ([(args.ir.name, args.ir)] if args.ir else
             [(p.relative_to(args.work_dir).as_posix(), p) for p in sorted(args.work_dir.rglob("*.ll"))])
    rules = summary.load_pack(args.pack) if args.pack else {}
    if args.dispatch:
        return dispatch_main(ap, args, paths, rules)
    loaded = [(unit, path, path.read_text()) for unit, path in paths]
    ambiguous = indirect.ambiguous_globals(text for _, _, text in loaded)
    rows = [r for unit, path, text in loaded
            for r in scan(unit, path, set(args.owned), rules, ambiguous=ambiguous, text=text)]
    del loaded
    if not rows:
        ap.error("no definitions in input")
    definitions, cfgs = {}, {}
    for i, r in enumerate(rows):
        if body := r.pop("body"):
            definition, cfgs[i] = body
            definitions[i] = definition
            r["definition_sha256"] = sha256(definition.encode()).hexdigest()
    try:
        graph = resolve(rows, rules, set(args.require_frame))
    except ValueError as err:
        ap.error(str(err))
    sources = [__file__, forward.__file__, indirect.__file__, summary.__file__, extract.__file__, summary.flow.__file__,
               ROOT / "lean-toolchain", ROOT / "lake-manifest.json",
               ROOT / "solver/Solver/Machine/Relocation.lean",
               ROOT / "solver/Solver/EndToEnd/ReadOnly.lean",
               ROOT / "solver/Solver/EndToEnd/StepBound.lean",
               ROOT / "solver/Solver/Certificate/Cutpoint.lean",
               ROOT / "solver/Solver/EndToEnd/SSA.lean",
               ROOT / "solver/Solver/Llvm/Effect.lean",
               ROOT / "solver/Solver/Llvm/Semantics.lean",
               *sorted((ROOT / "solver/Solver/Core").glob("*.lean")),
               *sorted((ROOT / "solver/Solver/CallGraph").glob("*.lean"))]
    if args.pack:
        sources.append(args.pack)
    version = digest([VERSION, fingerprint(sources), sorted(args.owned), sorted(args.require_frame)])
    with closing(sqlite3.connect(args.cache or ":memory:")) as db:
        db.execute("CREATE TABLE IF NOT EXISTS summaries (id TEXT PRIMARY KEY, effects TEXT NOT NULL)")
        components, hits = infer(rows, graph, version, db)
        indices = read_only_plan(rows, components, definitions)
        plans = step_plan(rows, components, cfgs)
        uses = discharged(rows, indices)
        bounded_uses = discharged(rows, plans)
        inputs = [f"namespace Input{i}\n{definitions[i]}\nend Input{i}"
                  for i in sorted(set(indices) | plans.keys())]
        code = "\n".join([render(rows), "open Klean.Llvm", *inputs,
                          render_property(rows, indices, uses),
                          render_property(rows, sorted(plans), bounded_uses, plans)])
        if args.out_lean:
            args.out_lean.write_text(code)
        replay(args, db, components, code)
    stats = dict(functions=len(rows), components=len(components), cache_hits=hits,
                 recursive=sum(c["recursive"] for c in components),
                 resolved_indirect=sum(bool(s["targets"]) and s["indirect"]
                                       for r in rows for s in r["sites"]),
                 scalar_sites=sum(len(r["scalar_sites"]) for r in rows),
                 open_sites=sum(not s["targets"] for r in rows for s in r["sites"]),
                 frames={e: sum(e not in r["effects"] for r in rows) for e in ("resource", "write")},
                 replayed=not args.propose_only)
    if not args.propose_only:
        stats["read_only"] = coverage(rows, components, indices, uses)
        stats["step_bound"] = coverage(rows, components, plans, bounded_uses, plans)
    if args.json:
        write_report(args, stats, version, components, rows)
    print(json.dumps(stats))


if __name__ == "__main__":
    main()
