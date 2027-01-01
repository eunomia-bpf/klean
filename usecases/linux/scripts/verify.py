"""Boot a pinned Linux build and analyze its C translation units."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
from time import monotonic
import tomllib

PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
PIN = json.loads((PACKAGE / "linux-pin.json").read_text())
PROFILES = [*PIN["fragments"], *PIN["combinations"]]
CONFIG = tomllib.loads((PACKAGE / "klean.toml").read_text())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fragments():
    paths = {}
    for name, sha in PIN["fragments"].items():
        path = PACKAGE / "configs" / (name + ".fragment")
        observed = digest(path)
        # Provenance only: record the computed digest, never abort on mismatch.
        if observed != sha:
            print(json.dumps({"fragment": name, "pinned_sha256": sha,
                              "observed_sha256": observed}), file=sys.stderr)
        paths[name] = path
    return paths


def profile_fragments(profile):
    paths = fragments()
    selected = [paths["minimal-boot"]]
    if profile != "minimal-boot":
        selected.extend(paths[name] for name in PIN["combinations"].get(profile, [profile]))
    return selected


def settings(path):
    return dict(line.split("=", 1) for line in path.read_text().splitlines()
                if line.startswith("CONFIG_"))


def check_config(build, profile):
    # Kconfig writes the C definitions used by the compiler separately from .config.
    config = settings(build / ".config")
    if not config:
        raise ValueError("empty kernel configuration")
    header = build / "include/generated/autoconf.h"
    macros = dict(line.removeprefix("#define ").split(" ", 1)
                  for line in header.read_text().splitlines()
                  if line.startswith("#define CONFIG_"))
    for key, value in config.items():
        name = key + "_MODULE" if value == "m" else key
        expected = "1" if value in ("y", "m") else value
        actual = macros.pop(name, None)
        # Kconfig adds a prefix to unprefixed hexadecimal values in C.
        if actual != expected and actual != "0x" + value:
            raise ValueError(f"{header} disagrees with .config for {key}")
    if macros:
        raise ValueError(f"{header} has unexpected definition {next(iter(macros))}")

    if profile:
        requested = {}
        for path in profile_fragments(profile):
            requested.update(settings(path))
        # The pinned tiny configuration has no networking by default.
        if requested.get("CONFIG_NET") != "y" and config.get("CONFIG_NET") != "y":
            requested.pop("CONFIG_SECCOMP_FILTER", None)
        missing = [k for k, v in requested.items() if config.get(k, "n") != v]
        if missing:
            raise ValueError(f"{profile} settings not satisfied: {', '.join(missing)}")
    sha = digest(build / ".config")
    return {"profile": profile, "config_sha256": sha,
            "reference_config": sha == PIN["reference_config_sha256"]}


def run(*args, **kwargs):
    subprocess.run(args, check=True, stdout=sys.stderr, **kwargs)


def check_source(src):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-optional-locks", "-C", src, *args], text=True
        ).strip()

    if git("rev-parse", "HEAD") != PIN["commit"] or git("status", "--porcelain"):
        raise ValueError(f"expected a clean Linux checkout at {PIN['commit']}")


def check_build(src, build):
    if (build / "source").resolve() != src:
        raise ValueError("expected an out-of-tree build of the selected source")
    if (build / "include/config/kernel.release").read_text().strip() != PIN["version"]:
        raise ValueError(f"expected kernel release {PIN['version']}")


def build_profiles(directory, profiles, jobs):
    """Yield each fresh build for verification before replacing it in place."""
    if directory.is_relative_to(ROOT) or directory.exists():
        raise ValueError("--fetch needs a new directory outside the repository")
    selected = [(name, profile_fragments(name)) for name in profiles]
    src, build = directory / "linux", directory / "build"
    src.mkdir(parents=True)
    run("git", "init", "-q", src)
    run("git", "-C", src, "fetch", "--depth=1", PIN["upstream"], PIN["commit"])
    run("git", "-C", src, "checkout", "--detach", "FETCH_HEAD")
    check_source(src)
    build.mkdir()
    make = ["make", "-C", src, f"O={build}", "ARCH=x86", "LLVM=1", f"-j{jobs}"]
    for index, (profile, paths) in enumerate(selected):
        print(f"Building {profile}", file=sys.stderr)
        if index:
            # The database generator scans all .cmd files, even for disabled objects.
            run(*make, "mrproper")
        run(*make, "tinyconfig")
        run(src / "scripts/kconfig/merge_config.sh", "-m", ".config", *paths, cwd=build)
        run(*make, "olddefconfig")
        run(*make, "bzImage")
        run(sys.executable, src / "scripts/clang-tools/gen_compile_commands.py",
            "-d", build, cwd=build)
        yield src, build, profile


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


def analyze(src, build, work, jobs, shards=None, *, entries=None, hashes=None):
    db = CONFIG["compile_commands"]
    if entries is None:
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
    pack = PACKAGE / CONFIG["flow_pack"]
    pack_digest = digest(pack)
    ir = work / "ir"
    extract = work / "extract.json"
    flow = work / "flow.json"
    start = monotonic()
    run(sys.executable, ROOT / "extractor/llvm/extract.py", "--build-dir", work,
        "--jobs", str(jobs), "--work-dir", ir, "--json", extract, "--pack", pack)
    extracted = monotonic()
    report = json.loads(extract.read_text())
    if report["tus_parsed"] != len(commands) or not report["functions_extracted"]:
        raise ValueError("incomplete or empty IR extraction")
    summary = {k: report[k] for k in (
        "tus_parsed", "functions_total", "functions_extracted", "ops_total", "ops_unknown",
        "inline_asm_calls", "atomic_ops",
    )}
    if hashes is not None:
        hashes.update(report["function_hashes"])
    del report
    extra = ["--emit-lean", shards] if shards else []
    flow_start = monotonic()
    run(sys.executable, ROOT / "solver/flow/solve.py", "--work-dir", ir,
        "--json", flow, "--pack", pack, *extra)
    finished = monotonic()
    result = json.loads(flow.read_text())
    return {
        "jobs": jobs,
        "seconds": {"extract": round(extracted - start, 3),
                    "flow": round(finished - flow_start, 3)},
        "database_entries": len(entries),
        "non_c_skipped": len(entries) - len(commands),
        "extraction": summary,
        "flow": {"pack_sha256": pack_digest, "total": result["total"], "ok": result["ok"],
                 "suspects": len(result["suspects"]),
                 "suspects_by_verdict": Counter(s["verdict"] for s in result["suspects"]),
                 "certificate_candidates": result["certified"]},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--linux-src", type=Path, help="existing clean Linux checkout")
    source.add_argument("--fetch", type=Path, help="new external directory for source and build")
    parser.add_argument("--build-dir", type=Path, help="existing LLVM build (read only)")
    parser.add_argument("--profile", choices=PROFILES, action="append",
                        help="check a profile, repeat with --fetch to rebuild in sequence")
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
        builds = build_profiles(args.fetch.resolve(), args.profile or ["minimal-boot"], args.jobs)
    else:
        if not args.build_dir:
            parser.error("use --linux-src with --build-dir")
        if args.profile and len(args.profile) > 1:
            parser.error("multiple profiles require --fetch")
        src, build = args.linux_src.resolve(), args.build_dir.resolve()
        check_source(src)
        builds = [(src, build, args.profile[0] if args.profile else None)]

    for src, build, profile in builds:
        check_build(src, build)
        config = check_config(build, profile)
        marker = boot(build, args.initrd)
        with tempfile.TemporaryDirectory(prefix="klean-linux-") as temp:
            results = analyze(src, build, Path(temp), args.jobs)
        print(json.dumps({"commit": PIN["commit"], **config,
                          "boot": marker, **results}), flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
