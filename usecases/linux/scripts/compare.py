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

# Keep the optional files last so the common hashes retain their database indices.
SOURCES = ("kernel/seccomp.c", "kernel/fork.c", "fs/open.c", "fs/read_write.c",
           "mm/memory.c", "mm/page_alloc.c")
BPF_SOURCES = ("kernel/bpf/core.c", "kernel/bpf/syscall.c")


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


def sample(entries, src, build, work, sources=None):
    # Keep the same indices in each run. The extractor keys hashes by name and file.
    wanted = [src / name for name in (sources or SOURCES)]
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
        selected[path] = dict(entry, command=shlex.join(args))
    missing = [str(path.relative_to(src)) for path in wanted if path not in selected]
    if missing:
        raise ValueError(f"missing compilation commands: {', '.join(missing)}")
    return [selected[path] for path in wanted]


def delta(base, current):
    common = base.keys() & current.keys()
    return {"added": len(current.keys() - common), "removed": len(base.keys() - common),
            "changed": sum(base[key] != current[key] for key in common)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linux-src", type=Path, required=True)
    parser.add_argument("--build-dir", type=Path, required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    args = parser.parse_args()
    src, build = args.linux_src.resolve(), args.build_dir.resolve()
    verify.check_source(src)
    verify.check_build(src, build)
    baseline = verify.check_config(build, "minimal-boot")
    db = json.loads((build / verify.CONFIG["compile_commands"]).read_text())
    clang = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
    for profile in verify.PIN["fragments"]:
        with tempfile.TemporaryDirectory(prefix="klean-sample-") as temp:
            work = Path(temp)
            config = configure(src, build, work, profile, clang)
            options = verify.settings(work / ".config")
            sources = SOURCES + (BPF_SOURCES if options.get("CONFIG_BPF_SYSCALL") == "y" else ())
            hashes = {}
            result = verify.analyze(src, build, work, args.jobs,
                                    entries=sample(db, src, build, work, sources), hashes=hashes)
            if profile == "minimal-boot":
                base_options, base_hashes = options, hashes
            print(json.dumps({
                "scope": "fixed-sample", "sources": sources, "commit": verify.PIN["commit"],
                "build_config_sha256": baseline["config_sha256"], "clang": clang, **config,
                "options_vs_minimal": delta(base_options, options),
                "functions_vs_minimal": delta(base_hashes, hashes), **result,
            }), flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
