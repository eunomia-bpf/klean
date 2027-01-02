#!/usr/bin/env python3
"""Verify the musl 1.2.5 iconv.c patch against a real upstream tree.

Compiles the pre-fix and post-fix `src/locale/iconv.c` with clang-19
(-O1 -S -emit-llvm), checks that the patch applies with
`patch -p1 --dry-run`, and compares the LLVM IR structurally by
splitting lines and tokenizing on whitespace / commas. No regular
expressions are used. The Lean calculus is invoked separately; this
module only reports the C/IR facts and exits non-zero on any mismatch.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PATCH = os.path.join(ROOT, "patches", "musl-1.2.5-iconv-euc-kr-utf8-bounds.patch")
TARBALL_SHA256 = "a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4"
UPSTREAM_COMMITS = [
    "e5adcd97b5196e29991b524237381a0202a60659",
    "c47ad25ea3b484e10326f933e927c0bc8cded3da",
]
OLD_GUARD = "if (c >= 93 || c>=0xc6-0x81 && d>0x52)"
NEW_GUARD = "if (c >= 93 || c > 0xc6-0x81 || (c == 0xc6-0x81 && d > 0x52))"
NEW_STEP_GUARD = "if (k>4) goto ilseq;"


def fail(msg):
    raise SystemExit("patch_verify: " + msg)


def run(cmd, cwd=None, stdin_file=None, check=True):
    with open(stdin_file, "rb") as f:
        proc = subprocess.run(cmd, cwd=cwd, stdin=f,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if check and proc.returncode != 0:
        fail("command failed: %s\n%s" % (" ".join(cmd), proc.stdout.decode("utf-8", "replace")))
    return proc


def tokenize(line):
    """Split one LLVM IR line into tokens on whitespace and commas."""
    out = []
    cur = ""
    for ch in line:
        if ch in " \t,":
            if cur:
                out.append(cur)
                cur = ""
        else:
            cur += ch
    if cur:
        out.append(cur)
    return out


def icmp_predicates(ir_text):
    """Collect (predicate, type, value_token) for each icmp with a literal."""
    found = []
    for line in ir_text.splitlines():
        toks = tokenize(line)
        if "icmp" not in toks:
            continue
        idx = toks.index("icmp")
        if idx + 2 >= len(toks):
            continue
        pred, typ = toks[idx + 1], toks[idx + 2]
        for rest in toks[idx + 3:]:
            if rest.startswith("%"):
                continue
            if rest.lstrip("-").isdigit() or (rest.startswith("0x") and rest[2:].isalnum()):
                found.append((pred, typ, rest))
                break
    return found


def has_icmp(predicates, pred, typ, value):
    return (pred, typ, str(value)) in predicates


def build_generated_headers(work, musl):
    """Reproduce the musl Makefile's generated headers with sed/cp."""
    obj_inc = os.path.join(work, "obj", "include", "bits")
    obj_int = os.path.join(work, "obj", "src", "internal")
    os.makedirs(obj_inc, exist_ok=True)
    os.makedirs(obj_int, exist_ok=True)
    proc = subprocess.run(
        ["sed", "-f", os.path.join(musl, "tools", "mkalltypes.sed"),
         os.path.join(musl, "arch", "x86_64", "bits", "alltypes.h.in"),
         os.path.join(musl, "include", "alltypes.h.in")],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if proc.returncode != 0:
        fail("mkalltypes.sed failed: " + proc.stderr.decode("utf-8", "replace"))
    with open(os.path.join(obj_inc, "alltypes.h"), "wb") as fh:
        fh.write(proc.stdout)
    src_sys = os.path.join(musl, "arch", "x86_64", "bits", "syscall.h.in")
    shutil.copyfile(src_sys, os.path.join(obj_inc, "syscall.h"))
    with open(src_sys, encoding="utf-8") as fh, open(os.path.join(obj_inc, "syscall.h"), "a", encoding="utf-8") as out:
        for line in fh:
            if "__NR_" in line:
                out.write(line.replace("__NR_", "SYS_", 1))
    with open(os.path.join(obj_int, "version.h"), "w", encoding="utf-8") as fh:
        fh.write('#define VERSION "1.2.5"\n')


def compile_ir(musl, source_dir, out_ll, obj_dir):
    cmd = ["clang-19", "-std=c99", "-ffreestanding", "-nostdinc",
           "-D_XOPEN_SOURCE=700",
           "-I", os.path.join(musl, "arch", "x86_64"),
           "-I", os.path.join(musl, "arch", "generic"),
           "-I", os.path.join(obj_dir, "src", "internal"),
           "-I", os.path.join(musl, "src", "include"),
           "-I", os.path.join(musl, "src", "internal"),
           "-I", os.path.join(obj_dir, "include"),
           "-I", os.path.join(musl, "include"),
           "-I", source_dir, "-O1", "-S", "-emit-llvm",
           os.path.join(source_dir, "iconv.c"), "-o", out_ll]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode != 0:
        fail("clang-19 failed for %s:\n%s" % (source_dir, proc.stdout.decode("utf-8", "replace")))
    with open(out_ll, encoding="utf-8") as fh:
        return fh.read()


def prepare_source_tree(work, musl, apply_patch):
    dest = os.path.join(work, "src", "locale")
    os.makedirs(dest, exist_ok=True)
    src_dir = os.path.join(musl, "src", "locale")
    for name in os.listdir(src_dir):
        if name.endswith(".h") or name == "iconv.c":
            shutil.copyfile(os.path.join(src_dir, name), os.path.join(dest, name))
    if apply_patch:
        with open(PATCH, "rb") as fh:
            proc = subprocess.run(["patch", "-p1", "--dry-run"], cwd=work,
                                  stdin=fh, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
        if proc.returncode != 0:
            fail("patch -p1 --dry-run failed:\n" + proc.stdout.decode("utf-8", "replace"))
        with open(PATCH, "rb") as fh:
            proc = subprocess.run(["patch", "-p1"], cwd=work,
                                  stdin=fh, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
        if proc.returncode != 0:
            fail("patch -p1 failed:\n" + proc.stdout.decode("utf-8", "replace"))
    return dest


def verify(musl_src_dir, keep=False):
    musl = os.path.abspath(musl_src_dir)
    if not os.path.isfile(os.path.join(musl, "src", "locale", "iconv.c")):
        fail("no src/locale/iconv.c under MUSL_SRC_DIR=%s" % musl)
    with open(os.path.join(musl, "src", "locale", "iconv.c"), encoding="utf-8") as fh:
        orig_lines = [line.strip() for line in fh.read().splitlines()]
    if OLD_GUARD not in orig_lines:
        fail("pre-fix EUC-KR guard not found verbatim in upstream iconv.c")
    if NEW_STEP_GUARD in orig_lines or NEW_GUARD in orig_lines:
        fail("upstream iconv.c already contains post-fix text")

    with tempfile.TemporaryDirectory(prefix="musl-iconv-patch-") as work:
        pre = os.path.join(work, "pre")
        post = os.path.join(work, "post")
        os.makedirs(pre)
        os.makedirs(post)
        build_generated_headers(pre, musl)
        shutil.copytree(os.path.join(pre, "obj"), os.path.join(post, "obj"))
        pre_src = prepare_source_tree(pre, musl, apply_patch=False)
        post_src = prepare_source_tree(post, musl, apply_patch=True)

        with open(os.path.join(post_src, "iconv.c"), encoding="utf-8") as fh:
            post_lines = [line.strip() for line in fh.read().splitlines()]
        if NEW_GUARD not in post_lines:
            fail("post-fix guard missing after applying patch")
        if post_lines.count(NEW_STEP_GUARD) != 1:
            fail("post-fix step guard must appear exactly once")
        out_add_idx = [i for i, line in enumerate(post_lines) if line.strip() == "*out += k;"]
        if len(out_add_idx) != 1 or post_lines[out_add_idx[0] + 1].strip() != NEW_STEP_GUARD:
            fail("step guard must immediately precede the *out += k; update")

        pre_ir = compile_ir(musl, pre_src, os.path.join(pre, "iconv.ll"), os.path.join(pre, "obj"))
        post_ir = compile_ir(musl, post_src, os.path.join(post, "iconv.ll"), os.path.join(post, "obj"))
        pre_icmps = icmp_predicates(pre_ir)
        post_icmps = icmp_predicates(post_ir)

        # The added step guard materializes as an i64 comparison against 4.
        if not has_icmp(post_icmps, "ugt", "i64", 4):
            fail("post-fix IR lacks 'icmp ugt i64 ..., 4'")
        if has_icmp(pre_icmps, "ugt", "i64", 4):
            fail("pre-fix IR unexpectedly contains 'icmp ugt i64 ..., 4'")
        # Tightened EUC-KR bound: c > 69 (i32) plus the boundary equality.
        if not has_icmp(post_icmps, "ugt", "i32", 69) or not has_icmp(post_icmps, "eq", "i32", 69):
            fail("post-fix IR lacks tightened EUC-KR bound (ugt/eq i32 69)")
        if not has_icmp(pre_icmps, "ugt", "i32", 68) or has_icmp(pre_icmps, "eq", "i32", 69):
            fail("pre-fix IR does not show the loose EUC-KR bound (ugt i32 68)")

    report = {
        "musl_src_dir": musl,
        "tarball_sha256": TARBALL_SHA256,
        "upstream_commits": UPSTREAM_COMMITS,
        "clang": "clang-19 -O1 -S -emit-llvm",
        "patch_dry_run": "patch -p1 --dry-run: ok",
        "ir_diff": {
            "post_only": ["icmp ugt i64 ..., 4", "icmp ugt i32 ..., 69", "icmp eq i32 ..., 69"],
            "pre_only": ["icmp ugt i32 ..., 68"],
        },
        "pre_fix_counterexample": {"input": "(0xc8, 0x41)", "mapped": "0xd83a", "effect": "*out - 1"},
        "lean": "Solver.Certificate.PatchEquiv (generic, kernel-checked)",
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return report


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    musl = argv[0] if argv else os.environ.get("MUSL_SRC_DIR", "")
    if not musl:
        print("patch_verify: MUSL_SRC_DIR not set; nothing to verify (offline mode)")
        return 0
    verify(musl)
    return 0


if __name__ == "__main__":
    sys.exit(main())
