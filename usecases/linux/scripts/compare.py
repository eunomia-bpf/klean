"""Compare a fixed set of Linux translation units under pinned Kconfig profiles."""

import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

import verify

sys.path.insert(0, str(verify.PACKAGE))
from cross_config import idr, profiles, replay

# Keep the optional files last so the common hashes retain their database indices.
SOURCES = ("kernel/seccomp.c", "kernel/fork.c", "fs/open.c", "fs/read_write.c",
           "mm/memory.c", "mm/page_alloc.c")
BPF_SOURCES = ("kernel/bpf/core.c", "kernel/bpf/syscall.c")
ORDER = ["minimal-boot", *(p for p in verify.PROFILES if p != "minimal-boot")]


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


def sample(entries, src, build, work, selectors, sources=None):
    # Keep the same indices in each run. The extractor keys hashes by name and file.
    wanted = [src / name for name in (sources or SOURCES)]
    check = profiles.header(work, selectors)
    selected = {}
    for entry in entries:
        path = (build / entry["file"]).resolve()
        if path not in wanted:
            continue
        args = shlex.split(entry["command"])
        if path in selected or not args or args[0] != "clang":
            raise ValueError(f"expected one clang command for {path}")
        # linux/kconfig.h includes <generated/autoconf.h> through the include path.
        args[1:1] = ["-I", str(work / "include")]
        compile_at = args.index("-c")
        args[compile_at:compile_at] = ["-include", str(check)]
        selected[path] = dict(entry, command=shlex.join(args))
    missing = [str(path.relative_to(src)) for path in wanted if path not in selected]
    if missing:
        raise ValueError(f"missing compilation commands: {', '.join(missing)}")
    return [selected[path] for path in wanted]


def probe_flags(entry, build):
    # Remove the original output and input before reusing the Kbuild options.
    args = shlex.split(verify.replay_command(entry, build))
    source = (build / entry["file"]).resolve()
    if args[-4:-2] != ["-c", "-o"] or (build / args[-1]).resolve() != source:
        raise ValueError("expected Kbuild suffix -c -o output input")
    return args[:-4]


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


def delta(base, current):
    common = base.keys() & current.keys()
    return {"added": len(current.keys() - common), "removed": len(base.keys() - common),
            "changed": sum(base[key] != current[key] for key in common)}


def expected_selectors(profile):
    # Effective defaults for the pinned tinyconfig. The boot fragment requests
    # seccomp filters, but Kconfig only enables them with networking here.
    options = {}
    for path in verify.profile_fragments(profile):
        options.update(verify.settings(path))
    if options.get("CONFIG_NET") != "y":
        options.pop("CONFIG_SECCOMP_FILTER", None)
    options.setdefault("CONFIG_BPF", options["CONFIG_BPF_SYSCALL"])
    options.setdefault("CONFIG_NR_CPUS", "2" if options["CONFIG_SMP"] == "y" else "1")
    return profiles.selectors(options)


def check_profiles(reports):
    if [r["profile"] for r in reports] != ORDER:
        raise ValueError("expected each pinned profile once in baseline order")
    for report in reports:
        name = report["profile"]
        selected = report["selectors"]
        if selected != expected_selectors(name):
            raise ValueError(f"{name}: unexpected resolved selectors")
        for key in ("preempt_rt", "smp", "bpf_syscall"):
            if report["locks"][key] != selected["CONFIG_" + key.upper()]:
                raise ValueError(f"{name}: inconsistent lock mode for {key}")
    replay.check_matrix([r["locks"] for r in reports])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linux-src", type=Path, required=True)
    parser.add_argument("--build-dir", type=Path, required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    parser.add_argument("--lean", action="store_true", help="check lock traces and BPF ID graphs")
    args = parser.parse_args()
    src, build = args.linux_src.resolve(), args.build_dir.resolve()
    verify.check_source(src)
    verify.check_build(src, build)
    baseline = verify.check_config(build, "minimal-boot")
    db = json.loads((build / verify.CONFIG["compile_commands"]).read_text())
    clang = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
    reports = []
    for profile in ORDER:
        with tempfile.TemporaryDirectory(prefix="klean-sample-") as temp:
            work = Path(temp)
            config = configure(src, build, work, profile, clang)
            options = verify.settings(work / ".config")
            sources = SOURCES + (BPF_SOURCES if options.get("CONFIG_BPF_SYSCALL") == "y" else ())
            config["selectors"] = profiles.selectors(options)
            entries = sample(db, src, build, work, config["selectors"], sources)
            flags = probe_flags(entries[0], build)
            config["bounds"] = bounds(src, work, flags)
            # Use the exported migration calls for the probes. Built-in code
            # inlines scheduler internals from linux/sched.h instead.
            command = [*flags, "-DMODULE", "-c", "-o", "locks.o", str(replay.HERE / "locks.c")]
            locks = replay.extract(work, options, command)
            hashes = {}
            result = verify.analyze(src, build, work, args.jobs,
                                    entries=entries, hashes=hashes)
            commands = json.loads((work / verify.CONFIG["compile_commands"]).read_text())
            graphs, fd, guards = idr.extract(work, dict(zip(sources, commands, strict=True)), options)
            conflicts = idr.atomic_conflicts(locks["preempt_rt"], graphs)
            if profile == "minimal-boot":
                base_graphs = graphs
                base_options, base_hashes = options, hashes
            elif graphs and graphs != base_graphs:
                raise ValueError(f"{profile}: ID control flow differs from minimal")
            report = {
                "scope": "fixed-sample", "locks": locks, "sources": sources,
                "map_fd_graph": fd, "idr_graphs": graphs,
                "idr_guards": guards, "idr_atomic_conflicts": conflicts,
                "commit": verify.PIN["commit"],
                "build_config_sha256": baseline["config_sha256"], "clang": clang, **config,
                "options_vs_minimal": delta(base_options, options),
                "functions_vs_minimal": delta(base_hashes, hashes), **result,
            }
            reports.append(report)
            print(json.dumps(report), flush=True)
    check_profiles(reports)
    if args.lean:
        replay.prove(reports)
        idr.prove(reports)
    else:
        idr.check_matrix(reports)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
