"""Build the pinned shared library and account for every linked musl object."""
import argparse
import hashlib
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tarfile
import urllib.request

HERE = Path(__file__).resolve().parents[1]
PIN = json.loads((HERE / "musl-pin.json").read_text())


def database(build):
    # Clang writes one comma-terminated -MJ record per C compilation.
    entries = [json.loads(p.read_text().strip().removesuffix(","))
               for p in sorted((build / "obj").rglob("*.lo.json"))]
    log = (build / "make.log").read_text().splitlines()
    # musl pipes assembly through its CFI generator. Clang emits no -MJ
    # record for stdin, so preserve the actual recipe and original input.
    for line in log:
        if " | clang " in line:
            left, right = line.split(" | ", 1)
            args = shlex.split(right)
            entries.append(dict(directory=str(build), file=shlex.split(left)[-1],
                                command=line, output=args[args.index("-o") + 1]))
    link, = (line for line in log if f"-o {PIN['artifact']} " in line)
    objects = [s for s in shlex.split(link) if s.endswith(".lo")]
    if (not objects or sorted(objects) != sorted(e["output"] for e in entries)
            or len({e["file"] for e in entries}) != len(objects)):
        raise ValueError("compilation database does not match the link inputs")
    # -MJ records an absolute working directory. A moved build can otherwise
    # read a different source tree from the one checked against the archive.
    for entry in entries:
        source = (build / entry["file"]).resolve(strict=True)
        if (Path(entry["directory"]).resolve() != build
                or not source.is_relative_to(build.parent / "src")):
            raise ValueError(f"compilation outside the pinned build: {entry['file']}")
    return entries


def record_provenance(root, archive):
    """Record the observed archive digest as provenance only, never a gate."""
    observed = hashlib.sha256(archive.read_bytes()).hexdigest()
    (root / "musl-provenance.json").write_text(json.dumps({
        "name": "musl", "version": PIN["version"], "upstream": PIN["upstream"],
        "pinned_sha256": PIN["sha256"], "observed_sha256": observed,
    }, indent=2, sort_keys=True) + "\n")
    if observed != PIN["sha256"]:
        print(f"warning: release digest differs from pin (observed {observed}, pinned {PIN['sha256']})",
              file=sys.stderr)


def check_source(root):
    """Compare the full source inventory with the pinned release on replay."""
    archive = root / Path(PIN["upstream"]).name
    record_provenance(root, archive)
    src = root / "src"
    files = {p.relative_to(src) for p in src.rglob("*") if p.is_file()}
    with tarfile.open(archive) as release:
        for member in release:
            if member.isfile():
                path = Path(member.name).relative_to("musl-" + PIN["version"])
                if path not in files or (src / path).read_bytes() != release.extractfile(member).read():
                    raise ValueError(f"changed or missing source: {path}")
                files.remove(path)
    if files:
        raise ValueError("additional source files")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    args = ap.parse_args()
    root = args.directory.resolve()
    if root.is_relative_to(HERE.parents[1]):
        ap.error("choose a directory outside the checkout")
    root.mkdir(parents=True, exist_ok=True)
    archive = root / Path(PIN["upstream"]).name
    if not archive.exists():
        urllib.request.urlretrieve(PIN["upstream"], archive)
    record_provenance(root, archive)
    src, build = root / "src", root / "build"
    if src.exists() or build.exists():
        ap.error("use a fresh directory or replay the existing build with sweep.py")
    with tarfile.open(archive) as release:
        release.extractall(root, filter="data")
    (root / ("musl-" + PIN["version"])).rename(src)
    if (src / "VERSION").read_text().strip() != PIN["version"]:
        ap.error("release version mismatch")
    build.mkdir()
    with (build / "configure.log").open("w") as log:
        subprocess.run(["env", "CC=clang", "CFLAGS=-g -fno-discard-value-names",
                        "../src/configure", "--disable-static"], cwd=build, stdout=log, check=True)
    if "ARCH = " + PIN["arch"] not in (build / "config.mak").read_text().splitlines():
        ap.error("unexpected architecture")
    make = ["make", "CC=clang -MJ $@.json", PIN["artifact"]]
    for option, name in [("-n", "dry"), ("-j4", "make")]:
        with (build / (name + ".log")).open("w") as log:
            subprocess.run([*make, option], cwd=build, stdout=log, check=True)
    (build / "compile_commands.json").write_text(json.dumps(database(build), indent=1) + "\n")


if __name__ == "__main__":
    main()
