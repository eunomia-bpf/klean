"""Propose field certificates and replay them against SSA and ELF inputs.

The output covers immutable receiver columns, not all objects with a given
debug type. Each caller still needs a runtime binding. No report is returned
until all the generated Lean declarations have been checked.
"""
from collections import defaultdict
from io import StringIO
import json
from pathlib import Path
import struct
import sys
import tempfile

import forward
import scc_summary as scc
from scc_summary import extract, indirect

sys.path.insert(0, str(scc.ROOT))
from solver.Solver.CallGraph import replay


def columns(units, rows, quiet, plans):
    constants = defaultdict(list)
    for text in units.values():
        for m, flags in indirect._globals(text):
            if m[3] == "constant" and "external" not in flags:
                constants[m[1][1:]].append(m[4].split(" ", 1)[0])

    groups = defaultdict(list)
    for i, row in enumerate(rows):
        for k, site in enumerate(row["sites"]):
            ty = site.get("receiver_type")
            if not ty or not site.get("relocations"):
                continue
            if not all(j in quiet and j in plans for j in site["initial"]):
                continue
            if not all(constants[name] == [ty] for name, _ in site["slots"]):
                continue
            groups[ty, site["slots"][0][1]].append((i, k, site))
    for uses in groups.values():
        first = uses[0][2]
        for _, _, site in uses:
            if any(first[key] != site[key] for key in ("initial", "slots", "relocations")):
                raise ValueError("inconsistent receiver column")
    return groups


def field_names(units, rows, groups):
    pending = defaultdict(dict)
    for key, uses in groups.items():
        for i, _, site in uses:
            row = rows[i]
            pending[row["unit"]].setdefault(row["name"], []).append((key, site["operand"]))
    names = {}
    for unit, functions in pending.items():
        for fn in extract.iter_functions(units[unit]):
            if fn["name"] not in functions:
                continue
            defs = {a["result"]: a for _, _, a in extract.instructions(fn) if a.get("result")}
            for key, operand in functions[fn["name"]]:
                addr = extract.memory_operands(defs[operand]["raw"])[2]
                field = defs[addr]["field"]
                path = ".".join(field["path"])
                if names.setdefault(key, path) != path:
                    raise ValueError("inconsistent field names")
    return names


def program(rows, bodies, plans, roots):
    """Only callback bodies and their transitive imports need closed graphs."""
    needed = set()
    todo = list(roots)
    while todo:
        i = todo.pop()
        if i not in needed:
            needed.add(i)
            todo.extend(j for s in rows[i]["sites"] for j in s["targets"])
    keys = {i: j for j, i in enumerate(sorted(needed))}
    compact = []
    leaves = []
    for i, j in keys.items():
        row = rows[i]
        sites = [dict(s, **{key: [keys[t] for t in s[key]]
                            for key in ("targets", "initial", "updates")}) for s in row["sites"]]
        compact.append(dict(row, sites=sites))
        imports = ", ".join(f'({json.dumps(s["operand"])}, {s["initial"]})' for s in sites)
        ranks, limit = plans[i]
        fn = f'Input{i}.fn_{extract.lean_symbol(row["name"])}'
        body = f'⟨0x{row["implementation"]}, {fn}, [{imports}]⟩'
        leaves.append(f'(.leaf {j} ⟨{body}, {forward.pairs(ranks)}, {limit}⟩)')

    def tree(lo, hi):
        if hi - lo == 1:
            return leaves[lo]
        mid = (lo + hi) // 2
        return f"(.fork {mid} {tree(lo, mid)}\n{tree(mid, hi)})"

    lines = ["import Solver.CallGraph.FieldContract", scc.render(compact), "open Klean.Llvm"]
    for i in keys:
        lines.append(f"namespace Input{i}\n{bodies[i][0]}\nend Input{i}")
    lines += [f"def callbacks : Budget.Code := {tree(0, len(leaves))}",
              "theorem costs : Budget.Verified callbacks := "
              "Budget.verified (g := graph) (by decide +kernel)",
              "theorem quiet : ReadOnly.Verified callbacks.image := "
              "ReadOnly.verified graphOK (by decide +kernel) (by decide +kernel)"]
    return keys, compact, "\n".join(lines)


HEADER = """open Solver.CallGraph Solver.CallGraph.Field Solver.CallGraph.Relocation
open Klean.Llvm
set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""


def site(lines, rows, i, k, record, offset, inv, world, limit):
    caller = rows[i]["name"]
    sites = "[" + ", ".join(scc.siteTerm(s) for s in rows[i]["sites"]) + "]"
    fn = f"Input{i}.fn_{extract.lean_symbol(caller)}"
    field = f"⟨{json.dumps(record)}, {offset}⟩"
    lines.append(f"theorem use{i}_{k} : Field.SSA.SiteSafe (Field.SSA.spec fid {limit}) "
                 f"{world} {field} {fn} {sites} {k} := Field.SSA.siteSafe {inv} (by decide +kernel) rfl")
    return dict(caller=caller, ordinal=k)


def certificates(rows, groups, names, keys, compact, plans, offsets):
    lines = ["import Callers", "import Images", *(f"import {name}" for name in offsets),
             HEADER, "open SlotReplay"]
    ledger = []
    for number, ((ty, off), uses) in enumerate(sorted(groups.items())):
        region = f"Column{number}"
        record = ty.removeprefix("%struct.")
        first = uses[0][2]
        limit = max(plans[j][1] for j in first["initial"])
        lines += [f"namespace {region}", f'def fid : FieldId := ⟨{json.dumps(record)}, {off}⟩']
        entries, checks, writers, details = [], [], [], []
        for (table, pos), j, rel in zip(first["slots"], first["initial"],
                                        first["relocations"], strict=True):
            sec = rel["rela"]
            entries.append(scc.render_entry(compact, table, pos, keys[j], rel))
            writers.append(f'⟨.relocation, {rel["file_offset"]}, some fid, 8, '
                           f'some ⟨callbacks, {keys[j]}⟩⟩')
            unique = (f"Entry.uniqueOf sole{sec} sorted{sec} (by decide +kernel)"
                      if f"Offsets{sec}" in offsets else "by decide +kernel")
            checks.append(f"checkedCons ({unique}) (by decide +kernel) (")
            details.append(dict(table=table, callback=rows[j]["name"], section=sec,
                                relocation=rel["index"], file_offset=rel["file_offset"]))
        lines += [f'def entries : List Entry := [{", ".join(entries)}]',
                  'def base : World Field.SSA.Target := ⟨entries.map (Field.SSA.installation fid callbacks), '
                  f'[{", ".join(writers)}]⟩',
                  f'theorem checked : Field.SSA.Bound obj linked fid {limit} callbacks entries base :=',
                  '  Field.SSA.bound costs quiet (' + "\n    ".join(checks) + "rfl" +
                  ")" * (len(checks) + 1) + " (by decide +kernel) rfl rfl"]
        sites = [site(lines, rows, i, k, record, off, "checked.inv", "base", limit)
                 for i, k, _ in uses]
        lines.append(f"end {region}")
        ledger.append(dict(record=record, field=names[ty, off], byte_offset=off,
                           W=len(details), C=len(sites), writers=details, sites=sites,
                           step_bound=limit, read_only=True, write_footprint=[],
                           resource_balance=None))
    return "\n".join(lines), ledger


def callers(rows, bodies, groups, extra):
    indices = {i for uses in groups.values() for i, _, _ in uses}
    lines = ["import Callbacks", HEADER]
    for i in sorted(indices | extra.keys()):
        body = extra[i] if i in extra else bodies[i][0]
        lines.append(f"namespace Input{i}\n{body}\nend Input{i}")
    return "\n".join(lines)


def symbols(raw):
    start, = struct.unpack_from("<Q", raw, 40)
    stride, count = struct.unpack_from("<HH", raw, 58)
    headers = [struct.unpack_from("<II4QIIQQ", raw, start + i * stride) for i in range(count)]
    names = defaultdict(list)
    for tab, (_, kind, _, _, off, size, link, _, _, width) in enumerate(headers):
        if kind != 2 or width != 24:
            continue
        for j in range(size // width):
            pos, _, _, sec, value, extent = struct.unpack_from("<IBBHQQ", raw, off + j * width)
            start = headers[link][4] + pos
            names[raw[start:raw.index(0, start)]].append(([tab, j, value, extent], sec))
    return headers, names


def module_entry(obj, image, table, offset, target):
    raw = obj.read_bytes()
    headers, names = symbols(raw)
    (item, section), = names[table.encode()]
    (ref, _), = names[target.encode()]
    (dest, _), = symbols(image.read_bytes())[1][target.encode()]
    (rela, index), = [(i, k) for i, h in enumerate(headers) if h[1] == 4 and h[7] == section
                      for k, (addr, _, _) in enumerate(struct.iter_unpack("<QQq", raw[h[4]:h[4]+h[5]]))
                      if addr == item[2] + offset]
    return dict(input_object=item, input_function=ref, object=[0]*4, function=dest,
                rela=rela, index=index, ph=0, file_offset=headers[section][4]+item[2]+offset)


def module_input(units, rows, text, table, member, caller):
    m, = [m for m, _ in indirect._globals(text) if m[1] == "@" + table and m[3] == "constant"]
    ty = m[4].split(" ", 1)[0].removeprefix("%struct.")
    layout = extract.DataLayout(text, {"%" + k: v for k, v in extract.parse_types(text)})
    roots, slots, _ = indirect.initializers(m[0], {table})
    (offset, name), = [(indirect.slot_offset(layout, roots, key), next(iter(slot.initial)))
                       for key, slot in slots.items() if key == ("@" + table, member)]
    j, = [j for j, row in enumerate(rows) if row["name"] == name and not row["local"]]
    i, = [i for i, row in enumerate(rows) if row["name"] == caller]
    fn, = [fn for fn in extract.iter_functions(units[rows[i]["unit"]]) if fn["name"] == caller]
    k, = [k for k, site in enumerate(rows[i]["sites"]) if site["indirect"]]
    out = StringIO()
    extract.emit_lean_fn(out, fn)
    return ty, offset, j, i, k, out.getvalue().split("\ndef asmSites_")[0]


def module_proof(obj, image, rows, compact, plans, keys, table, info):
    record, offset, j, i, k, _ = info
    target = rows[j]["name"]
    rel = module_entry(obj, image, table, offset, target)
    entry = scc.render_entry(compact, table, offset, keys[j], rel)
    limit = plans[j][1]
    lines = ["import Fields", "import Solver.Certificate.LoadMap", HEADER,
             "open Solver.Binary.Artifact SlotReplay", "namespace Addition",
             f'noncomputable def input : File := load_map% {json.dumps(str(obj.resolve()))}',
             f'def fid : FieldId := ⟨{json.dumps(record)}, {offset}⟩',
             f'def entry : Entry := {entry}',
             f'def k := Field.SSA.spec fid {limit}',
             'def delta := Field.SSA.moduleDelta fid callbacks entry',
             'theorem verified (w : World Field.SSA.Target) :',
             '    Field.SSA.imported input linked entry = true ∧ WorldExtension k w delta :=',
             '  Field.SSA.importExtension costs quiet (by decide +kernel) (by decide +kernel)',
             'variable {w : World Field.SSA.Target} (h : WorldInv k w)',
             'include h in',
             'theorem preserve : WorldInv k (w.link delta) := (verified w).2.preserve h',
             'include h in']
    use = site(lines, rows, i, k, record, offset, "h", "w", limit)
    lines += ['theorem installed (w : World Field.SSA.Target) (base : WorldInv k w) :',
              '    Satisfies k (w.link delta) ⟨callbacks, entry.implementation⟩ :=',
              '  (preserve base).produced ⟨Field.SSA.installation fid callbacks entry,',
              '    List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl⟩',
              'end Addition']
    return "\n".join(lines), dict(record=record, byte_offset=offset, table=table, callback=target,
                                   W=1, C=1, site=use, step_bound=limit, read_only=True,
                                   write_footprint=[], resource_balance=None, section=rel["rela"],
                                   relocation=rel["index"], proof="Addition.preserve")


def verify(ir, image, module_ir, module_object, table, member, caller):
    units = {p.relative_to(ir).as_posix(): p.read_text() for p in sorted(ir.rglob("*.ll"))}
    elf = image.with_suffix(".o"), image
    rows, components, bodies, _ = scc.snapshot_inputs(units, elf)
    quiet = set(scc.read_only_plan(rows, components, bodies))
    plans = scc.step_plan(rows, components, {i: b[1] for i, b in bodies.items()})
    groups = columns(units, rows, quiet, plans)
    names = field_names(units, rows, groups)
    info = module_input(units, rows, module_ir.read_text(), table, member, caller)
    del units
    roots = {j for uses in groups.values() for j in uses[0][2]["initial"]}
    keys, compact, code = program(rows, bodies, plans, roots | {info[2]})
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        scc.check_module(out, "Callbacks", code)
        scc.check_module(out, "Callers", callers(rows, bodies, groups, {info[3]: info[5]}))
        # Share the section spacing proof across fields. No per-site target columns.
        selected = {uses[0][:2] for uses in groups.values()}
        sources = [dict(row, sites=[s for k, s in enumerate(row["sites"]) if (i, k) in selected])
                   for i, row in enumerate(rows)]
        offsets = []
        for name, source in replay.linked_proofs(sources, elf, "Callers"):
            if name == "SlotProof":
                break
            scc.check_module(out, name, source)
            if name.startswith("Offsets"):
                offsets.append(name)
        fields, ledger = certificates(rows, groups, names, keys, compact, plans, offsets)
        scc.check_module(out, "Fields", fields)
        addition, extension = module_proof(module_object, image, rows, compact, plans, keys, table, info)
        scc.check_module(out, "Addition", addition)
    return ledger, extension


def runtime_modules(rows, bodies, labels, ledger):
    """Replay the same phi families as installed_modules, retaining every arm."""
    groups = defaultdict(list)
    for i, row in enumerate(rows):
        for k, site in enumerate(row["sites"]):
            if a := site.get("installation"):
                groups[a["writer"], a["phi"], a["field"]].append((i, k, site))
    header = ("import Solver.CallGraph.FieldContract\n" + HEADER +
              "open Solver.EndToEnd\nnamespace SlotReplay\n")
    proofs = []
    checks = ["import InstallProof", header]
    for number, ((writer, phi, offset), uses) in enumerate(groups.items()):
        site = uses[0][2]
        fp = site.get("footprint")
        if not fp or any(u["installation"] != site["installation"] or
                         u["initial"] != site["initial"] for _, _, u in uses):
            raise ValueError("incomplete installation family")
        record, field = labels[rows[writer]["name"], phi, offset]
        family = f"family{number}"
        fid, ws, cert = f"field{number}", f"writers{number}", f"cert{number}"
        arms, writers, costs = [], [], []
        for j, rel in zip(site["initial"], site["installation"]["records"], strict=True):
            ranks, bound = scc.rank_blocks(bodies[j][1], [], {})
            arms.append(dict(callee=rows[j]["name"], pc=hex(rel["function"][2]),
                             linked_offset=rel["file_offset"], own_steps=bound))
            writers.append(f'⟨.store, {rel["file_offset"]}, some {fid}, 8, some {j}⟩')
            costs.append(f"  · exact ⟨_, {forward.pairs(ranks)}, {bound}, rfl, "
                         "StepBound.verifiedReturning (by decide +kernel), by decide +kernel⟩")
        limit = max(x["own_steps"] for x in arms)
        args = f"{fid} graph installed obj linked {family} footprint{number} {limit} {ws}"
        checks += [f'def {fid} : FieldId := ⟨{json.dumps(record)}, {offset}⟩',
                   f'def {ws} : List (Write Nat) := [{", ".join(writers)}]',
                   f'theorem {cert} : Runtime.Checked {args} := by',
                   f'  refine ⟨stored{number}, rfl, rfl, effects{number}, ?_, ?_⟩',
                   '  · intro e he',
                   f'    simp only [{family}, List.mem_cons, List.not_mem_nil, or_false] at he',
                   '    rcases he with ' + ' | '.join(['rfl'] * len(arms)) + ' <;> decide +kernel',
                   '  intro e he',
                   f'  simp only [{family}, List.mem_cons, List.not_mem_nil, or_false] at he',
                   '  rcases he with ' + ' | '.join(['rfl'] * len(arms)), *costs]
        checks += [f"run_meta unless Klean.constantOk (← Lean.getEnv) ``{cert} do",
                   '  throwError "unexpected store proof dependencies"']
        sites = []
        for i, k, use in uses:
            key = f"dispatch{i}_{k}"
            proofs.append(f"private theorem {key} : Runtime.Closed {args} ⟨{i}, {k}⟩ :=\n"
                          f"  {cert}.close (by decide +kernel)\n"
                          f"run_meta unless Klean.constantOk (← Lean.getEnv) ``{key} do\n"
                          '  throwError "unexpected proof dependencies"')
            sites.append(dict(caller=rows[i]["name"], ordinal=k, proof=key,
                              id=f'{rows[i]["implementation"]}:{use["block"]}:{use["index"]}'))
        ledger.append(dict(record=record, field=field, byte_offset=offset,
                           installer=rows[writer]["name"], phi=phi, alternatives=arms,
                           step_bound=limit, read_only=False, write_footprint=fp["globals"],
                           opaque_assembly=fp["templates"], sites=sites))
    yield "RuntimeStores", "\n".join(checks) + "\nend SlotReplay\n"
    for start in range(0, len(proofs), 32):
        yield f"RuntimeUses{start}", ("import RuntimeStores\n" + header +
                                      "\n".join(proofs[start:start+32]) + "\nend SlotReplay\n")


def verify_runtime(ir, image, labels):
    """Return site evidence only after checking the extracted graph, images and proofs."""
    units = {p.relative_to(ir).as_posix(): p.read_text() for p in sorted(ir.rglob("*.ll"))}
    elf = image.with_suffix(".o"), image
    rows, _, bodies, _ = scc.snapshot_inputs(units, elf)
    indices = set()
    for i, row in enumerate(rows):
        for site in row["sites"]:
            if a := site.get("installation"):
                indices.update((i, a["writer"], *site["footprint"]["bodies"]))
    if not indices:
        return []
    ledger = []
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        scc.check_module(out, "GraphProof", scc.render(rows))
        definitions = [f"namespace Input{i}\n{bodies[i][0]}\nend Input{i}" for i in sorted(indices)]
        scc.check_module(out, "Inputs", "import GraphProof\nopen Klean.Llvm\n" + "\n".join(definitions))
        scc.check_module(out, *scc.installation_images(elf))
        scc.check_module(out, *next(scc.installed_modules(rows, "Inputs")))
        for module, code in runtime_modules(rows, bodies, labels, ledger):
            scc.check_module(out, module, code)
    return ledger
