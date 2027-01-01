"""Exercise a shared object with both PLT and GOT-backed jumps."""
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "solver/isa"))
import linked_jump


def check(image):
    subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-fuse-ld=bfd", "-nostdlib", "-shared",
                    "-x", "assembler", "-", "-o", image], check=True, text=True, input="""
        .text
        .globl invoke
        invoke:
            call first@PLT
            call second@PLT
            mov second@GOTPCREL(%rip), %rax
            ret
    """)
    bias = 0x400000
    report = linked_jump.replay(image, ["first", "second", "absent"], bias)
    assert report["tiers"]["ClosedForProperty"] == 2
    assert report["missing"] == ["absent"]
    by_name = {r["symbol"]: r for r in report["entries"]}
    first, second = by_name["first"], by_name["second"]
    assert first["kind"] == "R_X86_64_JUMP_SLOT"
    assert second["kind"] == "R_X86_64_GLOB_DAT"

    # The final proposal names an existing relocation of the correct kind.
    # Only the decoder's displacement check separates it from the actual jump.
    for change, reason in [
        (dict(kind=second["kind"]), "missing dynamic relocation"),
        (dict(text="ff2500000000"), "incorrect jump bytes"),
        (dict(site=second["site"], kind=second["kind"]), "decide"),
    ]:
        try:
            linked_jump.verify(image, bias, [first | change])
        except ValueError as exc:
            assert reason in str(exc), exc
        else:
            raise AssertionError(f"accepted incorrect proposal {change}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp) / "library.so")
    print("Linked jump replay passed")
