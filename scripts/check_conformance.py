#!/usr/bin/env python3
"""Cross-check `klean conformance` JSON vectors against compiled C extracts."""
import ctypes, json, os, subprocess, sys, tempfile

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
work = tempfile.mkdtemp(prefix="klean-conf-")

def build(src, syms):
    so = os.path.join(work, os.path.basename(src) + ".so")
    subprocess.run(["gcc", "-O1", "-shared", "-fPIC", "-Dmain=klean_impl_main",
                    "-c", os.path.join(root, src), "-o", so + ".o"], check=True)
    subprocess.run(["gcc", "-shared", "-o", so, so + ".o"], check=True)
    lib = ctypes.CDLL(so)
    return lib

rnd = build("c/kernel/ringbuf_round.c", ["bpf_ringbuf_round_up_hdr_len"])
spc = build("c/kernel/ringbuf_space.c", ["bpf_ringbuf_has_space"])
wk = build("c/kernel/ringbuf_wakeup.c", ["ringbuf_commit_wake"])

class Ringbuf(ctypes.Structure):
    _fields_ = [("mask", ctypes.c_ulong), ("overwrite_mode", ctypes.c_int)]
class Wakebuf(ctypes.Structure):
    _fields_ = [("mask", ctypes.c_ulong), ("consumer_pos", ctypes.c_ulong)]

rnd.bpf_ringbuf_round_up_hdr_len.argtypes = [ctypes.c_uint32]
rnd.bpf_ringbuf_round_up_hdr_len.restype = ctypes.c_uint32
spc.bpf_ringbuf_has_space.argtypes = [ctypes.POINTER(Ringbuf), ctypes.c_ulong,
                                       ctypes.c_ulong, ctypes.c_ulong]
spc.bpf_ringbuf_has_space.restype = ctypes.c_int
wk.ringbuf_commit_wake.argtypes = [ctypes.POINTER(Wakebuf), ctypes.c_ulong, ctypes.c_uint64]
wk.ringbuf_commit_wake.restype = ctypes.c_int

vectors = json.load(open(sys.argv[1]))
bad = 0
for v in vectors:
    fn, inp, exp = v["fn"], v["inputs"], v["expected"]
    if fn == "roundRecLen":
        got = rnd.bpf_ringbuf_round_up_hdr_len(inp[0] & 0xbfffffff)
    elif fn == "hasSpace":
        mask, np, c, p, ow = inp
        rb = Ringbuf(mask, ow)
        got = 1 if spc.bpf_ringbuf_has_space(ctypes.byref(rb), np, c, p) else 0
    elif fn == "commitWakeup":
        mask, cons, rec, flags = inp
        rb = Wakebuf(mask, cons)
        got = 1 if wk.ringbuf_commit_wake(ctypes.byref(rb), rec, flags) else 0
    else:
        print("unknown fn", fn); sys.exit(2)
    if got != exp:
        print(f"MISMATCH {fn} {inp}: C={got} Lean={exp}")
        bad += 1
print(f"conformance cross-check: {len(vectors)} vectors, {bad} mismatches")
sys.exit(1 if bad else 0)
