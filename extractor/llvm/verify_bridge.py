"""Stream fresh Clang IR through the LLVM extractor and Flow lowering."""
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
import extract as llvm
import solve as flow
import summary


def source_path(path):
    # Clang searches for quoted includes next to the named input. Two symlink
    # names for the same file can therefore compile different programs.
    return path.parent.resolve() / path.name


def primary_input(ir, directory):
    # Clang prints the input in the module header as an LLVM byte string.
    # Decode escaped bytes together so non-ASCII filenames survive the check.
    header = re.match(r'(?:; ModuleID = [^\n]*\n)?source_filename = "([^"\n]+)"\n', ir)
    if not header:
        raise ValueError("missing Clang IR source_filename")

    def unescape(match):
        token = match[1]
        return b"\\" if token == b"\\" else bytes([int(token, 16)])

    name = re.sub(rb"\\(\\|[0-9A-Fa-f]{2})", unescape, header[1].encode())
    return source_path(directory / os.fsdecode(name))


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
    if not any(source_path(directory / arg) == source for arg in flags if arg.endswith(".c")):
        raise ValueError(f"compile command does not name {source}")
    cmd = [args[0], *flags, "-S", "-emit-llvm", "-o", "-"]
    ir = subprocess.check_output(cmd, cwd=directory, text=True)
    # A filename in the argument list can also be an option operand, e.g.
    # a forced include. Check the translation unit that actually produced IR.
    actual = primary_input(ir, directory)
    if actual != source:
        raise ValueError(f"expected primary input {source}, Clang emitted IR for {actual}")
    return ir


def lower(fn, rules):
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
    contract = None
    if rules is not None:
        # Use the same ordered projection as cached replay, replacing all
        # default actions. A contract alone also creates an obligation.
        actions, contract = summary.project(fn, rules, set())
        if not summary.lower_actions(fn, cfg, actions):
            raise ValueError("unsupported conditional acquisition")
    if contract is None and all(a == "ret" for _, a in cfg["actions"]):
        return None, [], []
    entry, post = contract or ([], [])
    return cfg, entry, post


def select_commands(database, targets):
    entries = []
    paths = set()
    spellings = {}
    for entry in json.loads(database.read_text()):
        if not entry["file"].endswith(".c"):
            continue
        directory = (database.parent / entry["directory"]).resolve()
        source = source_path(directory / entry["file"])
        entries.append((entry, directory, source))
        paths.add(source)
        spellings.setdefault(entry["file"], set()).add(source)
    if not targets:
        return entries

    selected = set()
    missing = []
    for target in targets:
        path = source_path(Path(target))
        if path in paths:
            selected.add(path)
        elif path.exists() or target not in spellings:
            missing.append(target)
        else:
            matches = spellings[target]
            if len(matches) > 1:
                raise ValueError(f"ambiguous compile commands for {target}: {sorted(map(str, matches))}")
            selected.update(matches)
    if missing:
        raise ValueError(f"missing compile commands for {sorted(missing)}")
    # Keep database order and every build configuration of a selected file.
    return [item for item in entries if item[2] in selected]


def units(database, targets):
    if targets and all(t.endswith(".ll") for t in targets):
        for target in targets:
            # Validate and print canonical IR so even single-line definitions
            # reach the same line-oriented parser as Clang's output.
            cmd = ["opt", "-S", "-passes=verify", "-o", "-", str(Path(target).resolve())]
            yield target, subprocess.check_output(cmd, text=True)
        return

    for entry, directory, source in select_commands(database, targets):
        yield str(source), compile_ir(entry, directory, source)


def main(database, targets, output, pack=None):
    rules = None
    if pack is not None:
        if sys.version_info < (3, 11):
            raise ValueError("flow_pack requires Python 3.11 or later")
        try:
            rules = summary.load_pack(Path(pack))
        except (OSError, ValueError) as exc:
            raise ValueError(f"flow_pack {pack!r}: {exc}") from exc
    count = 0
    with open(output, "w") as stream:
        for source, ir in units(Path(database), targets):
            count += 1
            if not ir.strip():
                raise ValueError(f"empty IR for {source}")
            functions = 0
            for fn in llvm.iter_functions(ir, asm_rules=rules):
                functions += 1
                try:
                    cfg, entry, post = lower(fn, rules)
                except ValueError as exc:
                    raise ValueError(f"{source} {fn['name']}: {exc}") from exc
                record = dict(source=source, function=fn["name"], cfg=cfg, entry=entry, post=post,
                              sites=list(llvm.asm_sites(fn)))
                print(json.dumps(record), file=stream)
            if functions != sum(line.startswith("define ") for line in ir.splitlines()):
                raise ValueError(f"incomplete extraction for {source}")
    print(count)


if __name__ == "__main__":
    try:
        main(sys.argv[1], json.loads(sys.argv[2]), *sys.argv[3:])
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
