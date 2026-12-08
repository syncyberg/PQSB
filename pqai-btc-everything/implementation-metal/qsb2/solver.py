"""The P2WSH lock's search on the solver in solver/ (GPU, or the CPU build of the same code).

A job holds the h + 1 BIP 143 preimages D_0 .. D_h of one transaction, cut so that the solver hashes only the block
with the locktime; the openings' scalars, sorted with their signs; and for each position its two digests and the
bounds of T's exact length. The solver varies the locktime and reports the locktimes at which every position has an
opening, each used once. The host checks every report again in Python. The job format is the solver's mode 4.
"""
import os
import struct
import subprocess
import tempfile

from . import predicate as pr
from .tx import SEQ_NO_RELATIVE

N = pr.N
MAGIC = b'QSBJOB3\0'
LOCKTIME_START, LOCKTIME_COUNT = 500_000_000, 1 << 29
FULL_LOAD_BATCH = 1 << 24          # tries of one launch on a GPU: an RTX 5090 stays near full load
HERE = os.path.dirname(os.path.abspath(__file__))
SOLVER_DIR = os.path.join(os.path.dirname(HERE), 'solver')

_K = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
_M = 0xffffffff


def _ror(x, n): return ((x >> n) | (x << (32 - n))) & _M


def _compress(s, block, rounds=64):
    w = list(struct.unpack('>16I', block)) if rounds == 64 else list(struct.unpack(f'>{rounds}I', block[:4 * rounds]))
    for i in range(16, rounds):
        s0 = _ror(w[i - 15], 7) ^ _ror(w[i - 15], 18) ^ (w[i - 15] >> 3)
        s1 = _ror(w[i - 2], 17) ^ _ror(w[i - 2], 19) ^ (w[i - 2] >> 10)
        w.append((w[i - 16] + s0 + w[i - 7] + s1) & _M)
    a, b, c, d, e, f, g, h = s
    for i in range(rounds):
        t1 = (h + (_ror(e, 6) ^ _ror(e, 11) ^ _ror(e, 25)) + ((e & f) ^ (~e & g)) + _K[i] + w[i]) & _M
        t2 = ((_ror(a, 2) ^ _ror(a, 13) ^ _ror(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) & _M
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & _M, c, b, a, (t1 + t2) & _M
    return a, b, c, d, e, f, g, h


def sha256_midstate(data):
    """The SHA-256 state after `data`, whose length is a multiple of 64."""
    s = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
    for off in range(0, len(data), 64):
        s = [(x + y) & _M for x, y in zip(s, _compress(s, data[off:off + 64]))]
    return s


def _limbs(v):
    return struct.pack('<4Q', *[(v >> (64 * i)) & 0xffffffffffffffff for i in range(4)])


def _digest_block(pre):
    """One digest: the hash state in front of the block with the locktime, and the working variables after the rounds
    of that block that come before the locktime's word."""
    cut = (len(pre) - 8) // 64 * 64
    mid, at = sha256_midstate(pre[:cut]), len(pre) - 8 - cut
    return (struct.pack('<8I', *mid) + struct.pack('<QII', len(pre), len(pre) - cut, at)
            + struct.pack('<8I', *_compress(mid, pre[cut:], at // 4)) + pre[cut:])


def job(lock, tx, amount, start=LOCKTIME_START, count=LOCKTIME_COUNT):
    """Job bytes for one transaction (its sequence number fixed), over `count` locktimes from `start`."""
    order = sorted(range(lock.h), key=lambda i: lock.D[i])                  # the strict positions first
    out = MAGIC + struct.pack('<4I', 4, 1, 0, 1) + bytes(200) + struct.pack('<IIQ', lock.h, start, count)
    out += struct.pack('<II', lock.n, 1 | 4 | 8)                            # one scalar, digests shared, k = (q + 1) / 2
    out += b''.join(_limbs(x) for x in lock.s) + _limbs(pr.KINV)
    targets = sorted((v % N, j) for j, x in enumerate(lock.s) for v in (x, -x))
    out += struct.pack('<I', len(targets)) + b''.join(_limbs(v) + struct.pack('<I', j) for v, j in targets)
    out += struct.pack('<I', lock.h + 1)
    for i in order:
        a, L = pr.bounds(lock.D[i])
        out += _limbs(L) + _limbs(a - 1) + struct.pack('<II', i, i + 1)
    return out + b''.join(_digest_block(tx.bip143_preimage(0, lock.script[at:], amount)) for at in lock.codes)


def default_solver():
    """The GPU build if there is one; on 64-bit ARM, the CPU build with the SHA-256 instructions; else the CPU build."""
    for name in ('search', 'search_armsha_cpu', 'search_cpu'):
        path = os.path.join(SOLVER_DIR, name)
        if os.path.exists(path): return path
    return None


def is_cpu(solver):
    return os.path.basename(solver).endswith('_cpu')


def _run(solver, jobs, args, cpu_batch=1024):
    names = []
    try:
        for b in jobs:
            with tempfile.NamedTemporaryFile(suffix='.qsbjob', delete=False) as f:
                f.write(b)
            names.append(f.name)
        cmd = [solver] + names + [str(a) for a in args]
        if is_cpu(solver): cmd += ['--threads', str(os.cpu_count() or 1), '--batch', str(cpu_batch)]
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.returncode != 0: raise RuntimeError(f'solver failed ({p.returncode}): {p.stderr.strip()}')
        return [line.split() for line in p.stdout.splitlines()]
    finally:
        for n in names: os.unlink(n)


def search(lock, tx, amount, solver, group=None, log=None):
    """The signer's search on the solver: a run takes `group` sequence numbers, one job each, over 2^29 locktimes.
    Every hit is checked in Python. Sets the sequence number and locktime on tx; returns (solution, tries, seconds)."""
    group = group or (1 if is_cpu(solver) else 32)
    args = ['--max-hits', 1] + ([] if is_cpu(solver) else ['--batch', FULL_LOAD_BATCH])
    tries = seconds = 0; first = 1
    while True:
        jobs = []
        for seq in range(first, first + group):
            tx.inputs[0].sequence = SEQ_NO_RELATIVE | seq
            jobs.append(job(lock, tx, amount))
        lines = _run(solver, jobs, args, cpu_batch=1 << 20)
        for line in lines:
            if line and line[0] == 'DONE':
                d = dict(w.split('=') for w in line[1:]); tries += int(d['searched']); seconds += float(d['seconds'])
        k = 0
        for line in lines:
            if line and line[0] == 'JOB': k = int(line[1])
            elif line and line[0] == 'HIT':
                lt = int(dict(w.split('=') for w in line[1:])['b'])
                tx.inputs[0].sequence = SEQ_NO_RELATIVE | (first + k); tx.locktime = lt
                sol = lock.try_tx(tx, amount)
                if sol and lock.items_ok(tx, amount, sol): return sol, tries, seconds
                if log: log(f'  a report at sequence {first + k}, locktime {lt} that does not pass in Python: skipped')
        if log: log(f'  {tries:,} tries in {seconds:,.0f} s, sequence numbers to {first + group - 1}')
        first += group
