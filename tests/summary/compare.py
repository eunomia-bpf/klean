"""Compare a forward replay with the dispatch search or a previous forward report."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
sys.path.insert(0, str(ROOT / "usecases/linux/scripts"))
import dispatch
import reduced_product as rp


def baseline(files):
    # The backward solver changed from entry to exit certificates. Use the
    # implementation and theorem from the checkout being measured together.
    search = getattr(dispatch, "exit_facts", None) or dispatch.entry_facts
    pending = []
    header = "import Solver.EndToEnd.Dispatch\nopen Klean.Llvm Solver.EndToEnd\n"

    def flush():
        if pending:
            rp.cache.run_lean(header + "".join(pending), len(pending), rp.cache.MEMORY_MIB)
            pending.clear()

    for path in files:
        for fn in rp.extract.iter_functions(path.read_text()):
            key = str(path), fn["name"]
            if not any(i["op"] in ("cbr", "switch") for _, _, i in rp.extract.instructions(fn)):
                yield key, None, False
                continue
            code = rp.declaration(fn)
            result = search(fn)
            closed = result is not None and not any(result[1:3])
            if closed:
                i = len(pending)
                name = f"Before{i}.fn_{rp.extract.lean_symbol(fn['name'])}"
                facts = ", ".join(f"({json.dumps(p)}, {json.dumps(xs)})" for p, xs in result[0])
                joins = ", ".join(f"({json.dumps(p)}, {json.dumps(xs)})" for p, xs in result[3])
                pending.append(f"namespace Before{i}\n{code}end Before{i}\n"
                               f"theorem cert_{i} : Dispatch.Verified {name} false :=\n"
                               f"  Dispatch.verifiedJoins (facts := [{facts}]) (joins := [{joins}]) "
                               "(by decide +kernel)\n")
                if len(pending) == 16:
                    flush()
            yield key, sha256(code.encode()).hexdigest(), closed
    flush()


def previous(files, data, path):
    old = json.loads(path.read_text())
    for key in ("property", "unit", "ir_sha256"):
        assert old[key] == data[key], f"mismatched {key}"
    rows = iter(old["functions"])
    for path in files:
        for fn in rp.extract.iter_functions(path.read_text()):
            row = next(rows)
            key = str(path), fn["name"]
            assert key == (row["file"], row["name"])
            closed = row["status"] == "closed"
            code = rp.declaration(fn)
            digest = sha256(code.encode()).hexdigest()
            if closed:
                assert digest == row["ssa_sha256"]
            yield key, digest, closed
    assert next(rows, None) is None


def compare(directory, report, old=None):
    data = json.loads(report.read_text())
    rows = data["functions"]
    files = sorted(directory.rglob("*.ll"))
    assert data["ir_sha256"] == {str(f): sha256(f.read_bytes()).hexdigest() for f in files}
    before, after = set(), set()
    source = previous(files, data, old) if old else baseline(files)
    for (key, digest, closed), row in zip(source, rows, strict=True):
        assert key == (row["file"], row["name"])
        if closed:
            before.add(key)
        if row["status"] == "closed":
            assert digest == row["ssa_sha256"]
            after.add(key)
    print(json.dumps(dict(extracted=len(rows), before=len(before), after=len(after),
                          added=len(after-before), lost=len(before-after))))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("--before", type=Path, help="previous audited forward report on the same input")
    args = parser.parse_args()
    compare(args.directory, args.report, args.before)
