"""Check that the declarations proved in tests/llvm/SeqTraversal.lean are the
ones extracted from the pinned Linux fs/seq_file.c.

Set SEQ_FILE_IR to the extracted LLVM module. The test is skipped without it.
"""
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
BENCH = ROOT / "tests/llvm/SeqTraversal.lean"
NAMES = ["seq_list_start", "seq_hlist_next"]
sys.path.insert(0, str(ROOT / "extractor/llvm"))
from extract import emit_lean_fn, iter_functions


@unittest.skipUnless("SEQ_FILE_IR" in os.environ, "set SEQ_FILE_IR")
class Extraction(unittest.TestCase):
    def test_extracted_bodies(self):
        ir = Path(os.environ["SEQ_FILE_IR"]).read_text()
        pin = json.loads((ROOT / "usecases/linux/linux-pin.json").read_text())
        source = Path(re.search(r'^source_filename = "([^"]+)"', ir, re.M)[1])
        pristine = subprocess.check_output(
            ["git", "show", pin["commit"] + ":fs/seq_file.c"], cwd=source.parent.parent)
        self.assertEqual(source.read_bytes(), pristine)
        functions = {f["name"]: f for f in iter_functions(ir) if f["name"] in NAMES}
        checks = [BENCH.read_text(), "namespace SeqTraversal", "open Klean.Llvm"]
        for name in NAMES:
            out = io.StringIO()
            emit_lean_fn(out, functions[name])
            body = out.getvalue().splitlines()[0].split(" := ", 1)[1]
            checks.append(f"example : fn_{name} = ({body} : Fn) := rfl")
        result = subprocess.run(
            ["lake", "env", "lean", "-j1", "-M4096", "-DwarningAsError=true", "--stdin"],
            input="\n".join([*checks, "end SeqTraversal"]), text=True, cwd=ROOT,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertEqual(result.returncode, 0, result.stdout)


if __name__ == "__main__":
    unittest.main()
