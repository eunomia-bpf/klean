"""Boot a pinned Linux build and analyze its C translation units."""

import argparse
import hashlib
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import tomllib

PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
PIN = json.loads((PACKAGE / "linux-pin.json").read_text())
CONFIG = tomllib.loads((PACKAGE / "klean.toml").read_text())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fragments():
    paths = {}
    for name, sha in PIN["fragments"].items():
        path = PACKAGE / "configs" / (name + ".fragment")
        if digest(path) != sha:
            raise ValueError(f"fragment checksum mismatch: {path}")
        paths[name] = path
    return paths


def run(*args, **kwargs):
    subprocess.run(args, check=True, stdout=sys.stderr, **kwargs)


def check_source(src):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-optional-locks", "-C", src, *args], text=True
        ).strip()

    if git("rev-parse", "HEAD") != PIN["commit"] or git("status", "--porcelain"):
        raise ValueError(f"expected a clean Linux checkout at {PIN['commit']}")


def prepare(directory, profile, jobs):
    if directory.is_relative_to(ROOT) or directory.exists():
        raise ValueError("--fetch needs a new directory outside the repository")
    paths = fragments()
    src, build = directory / "linux", directory / "build"
    src.mkdir(parents=True)
    run("git", "init", "-q", src)
    run("git", "-C", src, "fetch", "--depth=1", PIN["upstream"], PIN["commit"])
    run("git", "-C", src, "checkout", "--detach", "FETCH_HEAD")
    check_source(src)
    build.mkdir()
    make = ["make", "-C", src, f"O={build}", "ARCH=x86", "LLVM=1", f"-j{jobs}"]
    run(*make, "tinyconfig")
    selected = [paths["minimal-boot"]]
    if profile != "minimal-boot":
        selected.append(paths[profile])
    run(src / "scripts/kconfig/merge_config.sh", "-m", ".config", *selected, cwd=build)
    run(*make, "olddefconfig")
    run(*make, "bzImage")
    run(sys.executable, src / "scripts/clang-tools/gen_compile_commands.py",
        "-d", build, cwd=build)
    return src, build


def boot(build, initrd):
    # Run uname in the guest, then ask QEMU to exit on reboot.
    cmdline = ('console=ttyS0 quiet panic=1 rdinit=/bin/sh -- -c '
               '"echo KLEAN_LINUX_BOOT_OK $(/bin/busybox uname -rm); '
               '/bin/busybox reboot -f"')
    log = subprocess.check_output([
        "qemu-system-x86_64", "-accel", "tcg", "-m", "256M",
        "-display", "none", "-monitor", "none", "-serial", "stdio",
        "-nic", "none", "-no-reboot", "-kernel", build / "arch/x86/boot/bzImage",
        "-initrd", initrd, "-append", cmdline,
    ], timeout=60, text=True, errors="replace")
    print(log, file=sys.stderr, end="")
    marker = f"KLEAN_LINUX_BOOT_OK {PIN['version']} {PIN['arch']}"
    if marker not in log.splitlines() or "Kernel panic" in log:
        raise ValueError(f"expected clean boot with {marker}")
    return marker


def replay_command(entry, build):
    # Kbuild's -Wp,-MMD,... would rewrite dependency files even with -emit-llvm.
    # Keep relative includes rooted at the real build, with IR output in scratch.
    if Path(entry["directory"]).resolve() != build:
        raise ValueError(f"stale build directory for {entry['file']}")
    args = shlex.split(entry["command"])
    if args.count("-o") != 1 or "-c" not in args:
        raise ValueError(f"expected a Kbuild compile command for {entry['file']}")
    flags = []
    tokens = iter(args)
    for arg in tokens:
        if arg in ("-MF", "-MT", "-MQ", "-MJ"):
            next(tokens)
        elif not arg.startswith(("-Wp,-MMD,", "-Wp,-MD,", "-MD", "-MMD",
                                 "-MF", "-MT", "-MQ", "-MJ")):
            flags.append(arg)
    return shlex.join(["env", "-C", str(build), *flags])


def analyze(src, build, work, jobs, shards=None):
    db = CONFIG["compile_commands"]
    entries = json.loads((build / db).read_text())
    commands = []
    for i, entry in enumerate(entries):
        path = (build / entry["file"]).resolve()
        if path.suffix != ".c":
            continue
        if not (path.is_relative_to(src) or path.is_relative_to(build)):
            raise ValueError(f"unexpected input: {path}")
        # The extractor flattens file names. Keep repeated basenames distinct.
        commands.append(dict(entry, file=f"{i}_{path.name}",
                             command=replay_command(entry, build)))
    if not commands:
        raise ValueError("no C translation units")
    (work / db).write_text(json.dumps(commands))
    ir = work / "ir"
    extract = work / "extract.json"
    flow = work / "flow.json"
    run(sys.executable, ROOT / "tools/kernel_extract.py", "--build-dir", work,
        "--jobs", str(jobs), "--work-dir", ir, "--json", extract)
    report = json.loads(extract.read_text())
    if report["tus_parsed"] != len(commands) or not report["functions_extracted"]:
        raise ValueError("incomplete or empty IR extraction")
    summary = {k: report[k] for k in (
        "tus_parsed", "functions_total", "functions_extracted", "ops_unknown",
        "inline_asm_calls", "atomic_ops",
    )}
    del report
    extra = ["--emit-lean", shards] if shards else []
    run(sys.executable, ROOT / "tools/kernel_flow.py", "--work-dir", ir,
        "--json", flow, *extra)
    result = json.loads(flow.read_text())
    return {
        "database_entries": len(entries),
        "non_c_skipped": len(entries) - len(commands),
        "extraction": summary,
        "flow": {"total": result["total"], "ok": result["ok"],
                 "suspects": len(result["suspects"]),
                 "certificate_candidates": result["certified"]},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--linux-src", type=Path, help="existing clean Linux checkout")
    source.add_argument("--fetch", type=Path, help="new external directory for source and build")
    parser.add_argument("--build-dir", type=Path, help="existing LLVM build (read only)")
    parser.add_argument("--profile", choices=PIN["fragments"], help="for --fetch only")
    parser.add_argument("--initrd", type=Path, help="static BusyBox initramfs")
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    args = parser.parse_args()
    if not args.initrd and args.build_dir:
        args.initrd = args.build_dir.resolve().parent / "initramfs.cpio.gz"
    if not args.initrd or not args.initrd.is_file():
        parser.error("supply a BusyBox initramfs with --initrd")
    if args.fetch:
        if args.build_dir:
            parser.error("--fetch creates its own build directory")
        src, build = prepare(args.fetch.resolve(), args.profile or "minimal-boot", args.jobs)
    else:
        if not args.build_dir or args.profile:
            parser.error("use --linux-src with --build-dir and without --profile")
        src, build = args.linux_src.resolve(), args.build_dir.resolve()
        check_source(src)
    if (build / "source").resolve() != src:
        parser.error("expected an out-of-tree build of the selected source")
    if (build / "include/config/kernel.release").read_text().strip() != PIN["version"]:
        parser.error(f"expected kernel release {PIN['version']}")
    sha = digest(build / ".config")
    marker = boot(build, args.initrd)
    with tempfile.TemporaryDirectory(prefix="klean-linux-") as temp:
        results = analyze(src, build, Path(temp), args.jobs)
    print(json.dumps({"commit": PIN["commit"], "config_sha256": sha,
                      "reference_config": sha == PIN["reference_config_sha256"],
                      "boot": marker, **results}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
