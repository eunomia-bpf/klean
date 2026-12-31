"""Stream fresh Clang IR through the LLVM extractor and Flow lowering."""
import json
from pathlib import Path
import shlex
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import kernel_extract as llvm
import kernel_flow as flow


def compile_ir(entry, directory, source):
    # Replay a trusted compilation database without replacing objects, dependency
    # files or the database itself. Keep relative include paths in the build.
    args = entry.get("arguments") or shlex.split(entry["command"])
    flags = []
    tokens = iter(args[1:])
    for arg in tokens:
        if arg in ("-o", "-MF", "-MT", "-MQ", "-MJ"):
            if next(tokens, None) is None:
                raise ValueError(f"missing argument to {arg}")
        elif arg in ("-c", "-MD", "-MMD", "-MP", "-MG", "-S", "-emit-llvm"):
            continue
        elif arg.startswith(("-Wp,-MMD,", "-Wp,-MD,", "-MF", "-MT", "-MQ", "-MJ")):
            continue
        elif arg.startswith(("@", "-save-temps", "-ftime-trace", "-serialize-diagnostics",
                             "-fprofile-instr-generate", "-fprofile-arcs", "-ftest-coverage")):
            raise ValueError(f"unsupported build option {arg}")
        else:
            flags.append(arg)
    if not any((directory / arg).resolve() == source for arg in flags if arg.endswith(".c")):
        raise ValueError(f"compile command does not name {source}")
    cmd = [args[0], *flags, "-S", "-emit-llvm", "-o", "-"]
    return subprocess.check_output(cmd, cwd=directory, text=True)


def lower(fn):
    # cfg_of_fn skips unresolved edge labels. Reject incomplete projections.
    labels = {label for label, _ in fn["blocks"]}
    if not fn["name"] or not labels or len(labels) != len(fn["blocks"]):
        raise ValueError("incomplete definition")
    for label, block in fn["blocks"]:
        for ins in block:
            if ins["op"] == "extram":
                raise ValueError(f"unknown LLVM operation in {label}: {ins['raw']}")
        if not block:
            raise ValueError(f"empty block {label}")
        term = block[-1]
        match term["op"]:
            case "br":
                targets = [term["target"]]
            case "cbr":
                targets = [term["t"], term["f"]]
            case "switch":
                targets = [term["default"], *(t for _, t in term["cases"])]
            case "callbr":
                targets = [term["t"], *term["other"]]
            case "ret" | "unreachable":
                targets = []
            case _:
                raise ValueError(f"missing terminator in {label}")
        if any(t.lstrip("%") not in labels for t in targets):
            raise ValueError(f"unresolved branch in {label}")
    cfg = flow.cfg_of_fn(fn)
    return cfg if any(a != "ret" for _, a in cfg["actions"]) else None


def units(database, targets):
    if targets and all(t.endswith(".ll") for t in targets):
        for target in targets:
            # Validate and print canonical IR so even single-line definitions
            # reach the same line-oriented parser as Clang's output.
            cmd = ["opt", "-S", "-passes=verify", "-o", "-", str(Path(target).resolve())]
            yield target, subprocess.check_output(cmd, text=True)
        return

    entries = json.loads(database.read_text())
    selected = []
    found = set()
    for entry in entries:
        if not entry["file"].endswith(".c"):
            continue
        directory = (database.parent / entry["directory"]).resolve()
        source = (directory / entry["file"]).resolve()
        matches = [t for t in targets if t == entry["file"] or Path(t).resolve() == source]
        if targets and not matches:
            continue
        found.update(matches)
        selected.append((entry, directory, source))
    if missing := set(targets) - found:
        raise ValueError(f"missing compile commands for {sorted(missing)}")
    for entry, directory, source in selected:
        yield str(source), compile_ir(entry, directory, source)


def main(database, targets, output):
    count = 0
    with open(output, "w") as stream:
        for source, ir in units(Path(database), targets):
            count += 1
            if not ir.strip():
                raise ValueError(f"empty IR for {source}")
            functions = 0
            for fn in llvm.iter_functions(ir):
                functions += 1
                try:
                    cfg = lower(fn)
                except ValueError as exc:
                    raise ValueError(f"{source} {fn['name']}: {exc}") from exc
                record = dict(source=source, function=fn["name"], cfg=cfg,
                              sites=list(llvm.asm_sites(fn)))
                print(json.dumps(record), file=stream)
            if functions != sum(line.startswith("define ") for line in ir.splitlines()):
                raise ValueError(f"incomplete extraction for {source}")
    print(count)


if __name__ == "__main__":
    main(sys.argv[1], json.loads(sys.argv[2]), sys.argv[3])
