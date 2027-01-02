"""Candidate admission for zero-instruction compiler barriers in Flow summaries.

The same shape is required by ``EnvSpec.Asm.Site.isBarrier`` and checked by
``Solver.Isa.Dispatch.Occurrence.barrierReplay``: a void, result-free call
with no operands, no control flow and clobber-only constraints whose `memory`
clobber carries a whitespace-only, escape-free template.
"""
import re

# LLVM's printed byte escapes, e.g. `\0A` for a newline. A template that
# uses escapes is not literally blank even when the decoded characters are
# whitespace, so the candidate filter refuses it instead of normalizing.
ESCAPE = re.compile(r"\\(?:\\|[0-9a-fA-F]{2}|.)")
BLANK = re.compile(r"[ \t\r\n]*\Z")


def is_barrier(ins):
    """Whether `ins` is the exact checked compiler-marker site."""
    site = ins.get("site")
    if not site or site.get("kind") != "emptyMemoryClobber":
        return False
    if site.get("callbr") or site.get("successors"):
        return False
    if site.get("result") is not None or ins.get("result") is not None:
        return False
    if site.get("signature") != "void" or site.get("operands"):
        return False
    if "sideeffect" not in (site.get("flags") or []):
        return False
    clobbers = site.get("clobbers") or []
    if "memory" not in clobbers:
        return False
    if site.get("constraints") != ",".join("~{" + c + "}" for c in clobbers):
        return False
    text = site.get("text", "")
    if ESCAPE.search(text):
        return False
    return BLANK.match(text) is not None
