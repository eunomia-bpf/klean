"""Replay module contracts with resolved Kconfig headers and existing Kbuild flags."""

import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import tomllib

import verify

sys.path.insert(0, str(verify.PACKAGE))
from cross_config import profiles


def configure(src, build, work, profile, clang):
    # Replay the pinned x86 tinyconfig recipe with the existing conf executable.
    # Do not inherit output paths such as KCONFIG_CONFIG or KCONFIG_AUTOHEADER.
    env = {k: v for k, v in os.environ.items() if not k.startswith(("KCONFIG_", "CONFIG_"))}
    env.update(srctree=str(src), ARCH="x86", SRCARCH="x86",
               KERNELVERSION=verify.PIN["version"].rstrip("+"),
               CC="clang", CC_VERSION_TEXT=clang, LD="ld.lld", AR="llvm-ar", NM="llvm-nm",
               OBJCOPY="llvm-objcopy", RUSTC="rustc", BINDGEN="bindgen", PYTHON3=sys.executable,
               CLANG_FLAGS="--target=x86_64-linux-gnu -fintegrated-as -Werror=unknown-warning-option "
                           "-Werror=ignored-optimization-argument -Werror=option-ignored "
                           "-Werror=unused-command-line-argument")
    env["PAHOLE_VERSION"] = subprocess.run(
        [src / "scripts/pahole-version.sh", "pahole"], text=True, stdout=subprocess.PIPE
    ).stdout.strip()

    def conf(target, **extra):
        verify.run(build / "scripts/kconfig/conf", "--" + target, src / "Kconfig",
                   cwd=work, env={**env, **extra})

    conf("allnoconfig", KCONFIG_ALLCONFIG=str(src / "kernel/configs/tiny-base.config"))
    tiny = [src / "kernel/configs/tiny.config", src / "arch/x86/configs/tiny.config"]
    for paths in (tiny, verify.profile_fragments(profile)):
        verify.run(src / "scripts/kconfig/merge_config.sh", "-m", "-Q", ".config", *paths,
                   cwd=work, env=env)
        conf("olddefconfig")
    conf("syncconfig")
    return verify.check_config(work, profile)


def bounds(src, work, flags):
    # Kbuild derives SPINLOCK_SIZE and NR_CPUS_BITS from kernel/bounds.c.
    # A stale size can invalidate the page table descriptor layout.
    asm = subprocess.check_output([*flags, "-S", "-o", "-", src / "kernel/bounds.c"],
                                  text=True)
    constants = {}
    for line in asm.splitlines():
        fields = line.split()
        if len(fields) >= 3 and fields[0] == ".ascii" and fields[1].startswith('"->'):
            constants[fields[1][3:]] = int(fields[2].lstrip("$"))
    if "SPINLOCK_SIZE" not in constants:
        raise ValueError("missing spinlock size in kernel bounds")
    header = work / "include/generated/bounds.h"
    header.write_text("#ifndef __LINUX_BOUNDS_H__\n#define __LINUX_BOUNDS_H__\n" +
                      "".join(f"#define {k} {v}\n" for k, v in constants.items()) +
                      "#endif\n")
    return constants


BIN = verify.ROOT / ".lake/build/bin"
MODULE = verify.PACKAGE / "module"


def extract(src, build, work, entry, selected, extra=()):
    args = shlex.split(verify.replay_command(entry, build))
    if args[3] != "clang" or args[-4:-2] != ["-c", "-o"]:
        raise ValueError("expected a pinned Clang compilation command")
    flags = [*args[:4], "-I", str(work / "include"),
             *(arg for arg in args[4:-4] if not arg.startswith(("-DKBUILD_", "-D__KBUILD_"))),
             "-include", str(profiles.header(work, selected))]
    bounds(src, work, flags)
    source = MODULE / "snapshot.c"
    cmd = [*flags, "-DMODULE", '-DKBUILD_MODNAME="snapshot"', '-DKBUILD_BASENAME="snapshot"',
           "-D__KBUILD_MODNAME=snapshot", *extra, "-c", "-o", str(work / "snapshot.o"), str(source)]
    db = [dict(file=str(source), directory=str(build), command=shlex.join(cmd))]
    (work / "compile_commands.json").write_text(json.dumps(db))
    ir = work / "ir"
    verify.run(BIN / "klean-extract", "llvm", "--build-dir", work, "--work-dir", ir,
               "--jobs", "1", "--json", work / "extract.json", cwd=verify.ROOT)
    report = json.loads((work / "extract.json").read_text())
    if (report["tus_parsed"] != 1 or report["ops_unknown"] or
            report["functions_extracted"] != report["functions_total"]):
        raise ValueError("incomplete module extraction")
    path, = ir.glob("*.ll")
    return path


def solve(path, pack):
    result = subprocess.check_output([BIN / "klean-solve", "protocol", pack, "--ir", path],
                                     cwd=verify.ROOT, text=True)
    return json.loads(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linux-src", type=Path, required=True)
    parser.add_argument("--build-dir", type=Path, required=True)
    args = parser.parse_args()
    src, build = args.linux_src.resolve(), args.build_dir.resolve()
    verify.check_source(src)
    verify.check_build(src, build)
    verify.check_config(build, "minimal-boot")
    db = json.loads((build / "compile_commands.json").read_text())
    entry, = [row for row in db if (build / row["file"]).resolve() == src / "kernel/reboot.c"]
    clang = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
    matrix = verify.PACKAGE / "cross_config/snapshot.toml"
    spec = tomllib.loads(matrix.read_text())
    results = {}
    for profile in spec["profiles"]:
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            config = configure(src, build, work, profile, clang)
            selected = profiles.selectors(verify.settings(work / ".config"))
            mode, = [m for m in spec["mode"] if m["when"].items() <= selected.items()]
            ir = extract(src, build, work, entry, selected)
            pack = matrix.parent / spec["protocol"]
            report = solve(ir, pack)
            name = spec["callback"]
            resource = mode["resource"]
            if (report["status"] != "proved" or report["block_bounds"][name] != mode["blocks"]
                    or not {f"acq:{resource}", f"rel:{resource}"} <= set(report["effects"][name])):
                raise ValueError(f"{profile}: unexpected callback contract")
            key = tuple(selected[k] for k in ("CONFIG_PREEMPT_RT", "CONFIG_SMP", "CONFIG_BPF"))
            if key in results or key[2] != selected["CONFIG_BPF_SYSCALL"]:
                raise ValueError(f"{profile}: inconsistent selector coverage")
            if report["setup"] != spec["paths"]:
                raise ValueError(f"{profile}: unexpected constructor exits")
            results[key] = report
            print(json.dumps(dict(**config, selectors=selected, **report)), flush=True)
    if len(results) != 8 or any(r != results[rt, smp, not bpf]
                                for (rt, smp, bpf), r in results.items()):
        raise ValueError("incomplete matrix or BPF-dependent module contract")


if __name__ == "__main__":
    main()
