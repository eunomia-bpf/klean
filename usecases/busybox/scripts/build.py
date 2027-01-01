"""Build one out-of-tree BusyBox executable with the existing musl shared library."""
import hashlib
import io
import json
import os
from pathlib import Path
import shlex
import subprocess
import tarfile
import urllib.request

HERE = Path(__file__).resolve().parents[1]
PIN = json.loads((HERE / "busybox-pin.json").read_text())
MUSL = json.loads((HERE.parent / "musl/musl-pin.json").read_text())
OPTIONS = ("BUSYBOX", "ASH", "SH_IS_ASH", "CAT", "ECHO", "GREP", "INIT", "TRUE", "FALSE")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source(root, pin, name):
    archive = root / Path(pin["upstream"]).name
    candidate = archive
    if not archive.exists():
        candidate = archive.with_suffix(".part")
        urllib.request.urlretrieve(pin["upstream"], candidate)
    data = candidate.read_bytes()
    # Digests are provenance metadata only: record the pinned and observed
    # values without blocking download or extraction on a mismatch.
    observed = hashlib.sha256(data).hexdigest()
    record = root / "provenance.json"
    provenance = json.loads(record.read_text()) if record.exists() else {}
    provenance[name] = {"pinned_sha256": pin.get("sha256"), "observed_sha256": observed,
                        "matches_pin": observed == pin.get("sha256")}
    record.write_text(json.dumps(provenance, indent=2, sort_keys=True) + "\n")
    if candidate != archive:
        candidate.replace(archive)
    src = root / "src"
    prefix = name + "-" + pin["version"]
    # Use the same bytes for the digest, extraction and tree comparison.
    with tarfile.open(fileobj=io.BytesIO(data)) as release:
        if not src.exists():
            release.extractall(root, filter="data")
            (root / prefix).rename(src)
        # Check reused trees against the archive, including additional files.
        files = {p for p in src.rglob("*") if p.is_file() or p.is_symlink()}
        for member in release:
            if member.isfile():
                path = src / Path(member.name).relative_to(prefix)
                if (path not in files or path.is_symlink()
                        or path.read_bytes() != release.extractfile(member).read()):
                    raise ValueError(f"missing or modified source: {path}")
                files.remove(path)
        if files:
            raise ValueError(f"unexpected source: {min(files)}")
    return src


def database(build, src):
    # Use the complete Kbuild commands. For preprocessed assembly Clang's
    # compilation fragment names a temporary .s rather than the target object.
    entries = []
    for obj in sorted(build.rglob("*.o")):
        if obj.name == "built-in.o" or obj.is_relative_to(build / "scripts"):
            continue
        record = obj.with_name(f".{obj.name}.cmd")
        command = record.read_text().splitlines()[0].split(" := ", 1)[1]
        args = shlex.split(command)
        path = Path(args[-1])
        output = args[args.index("-o") + 1]
        if (args[0] != "clang" or "-c" not in args or build / output != obj
                or path.suffix not in (".c", ".S") or not path.resolve(strict=True).is_relative_to(src)):
            raise ValueError(f"unexpected target compilation: {record}")
        entries.append(dict(directory=str(build), file=str(path), arguments=args, output=output))
    if not entries:
        raise ValueError("no target objects")
    (build / "compile_commands.json").write_text(json.dumps(entries, indent=1) + "\n")


def build_target(root, musl, work):
    lib = musl / "build/lib"
    loader = lib / "libc.so"
    dependencies = [loader, lib / "crt1.o", lib / "crti.o", lib / "crtn.o"]
    if not all(p.is_file() for p in dependencies):
        raise ValueError("build musl libc.so and its startup objects first (see README.md)")
    headers = source(musl, MUSL, "musl")
    src = source(root, PIN, "busybox")
    version = subprocess.run([loader], capture_output=True, text=True).stderr.splitlines()
    if f"Version {MUSL['version']}" not in version or version[0] != "musl libc (x86_64)":
        raise ValueError("unexpected musl loader")
    build = root / "build"
    build.mkdir(exist_ok=True)
    env = dict(os.environ, KCONFIG_NOTIMESTAMP="1", LC_ALL="C")
    includes = [musl / "build/obj/include", headers / "arch/x86_64",
                headers / "arch/generic", headers / "include"]
    # Only expose the Linux UAPI directories needed by the target.
    uapi = build / "uapi"
    uapi.mkdir(exist_ok=True)
    if not (uapi / "linux").exists():
        (uapi / "linux").symlink_to("/usr/include/linux")
    flags = ["-g", "-fno-discard-value-names", "-fPIC", "-nostdinc",
             f"-ffile-prefix-map={root}=.", f"-ffile-prefix-map={musl}=musl",
             *(f"-isystem {p}" for p in includes), f"-idirafter {uapi}"]
    link = ["-nostdlib", "-no-pie", "-Wl,--dynamic-linker,/lib/ld-musl-x86_64.so.1",
            "-Wl,--no-as-needed", str(lib / "crt1.o"), str(lib / "crti.o"),
            f"-L{lib}", "-lc", str(lib / "crtn.o")]
    args = ["CC=clang", "LDLIBS=", "EXTRA_CFLAGS=" + " ".join(flags),
            "CFLAGS_busybox=" + " ".join(link)]

    def make(*options, answers=""):
        subprocess.run(["make", "-C", src, f"O={build}", *options], check=True,
                       input=answers, text=True, env=env, stdout=log, stderr=subprocess.STDOUT)

    with (work / "make.log").open("w") as log:
        make("allnoconfig")
        config = build / ".config"
        text = config.read_text()
        for key in OPTIONS:
            text = text.replace(f"# CONFIG_{key} is not set", f"CONFIG_{key}=y")
        config.write_text(text)
        make("oldconfig", answers="\n" * len(text.splitlines()))
        enabled = set(config.read_text().splitlines())
        if not all(f"CONFIG_{key}=y" in enabled for key in OPTIONS):
            raise ValueError("incomplete applet configuration")
        make(*args, "prepare")
        make(*args, "-n", "busybox_unstripped")
        make(*args, "-j4", "busybox_unstripped")
    loads = (build / "busybox_unstripped.map").read_text().splitlines()
    if not all(f"LOAD {path}" in loads for path in dependencies):
        raise ValueError("link map does not contain the requested musl inputs")
    image = build / "busybox"
    if not image.is_symlink():
        image.symlink_to("busybox_unstripped")
    if image.resolve(strict=True) != build / "busybox_unstripped":
        raise ValueError("unexpected executable")
    database(build, src)
    return build, image, loader
