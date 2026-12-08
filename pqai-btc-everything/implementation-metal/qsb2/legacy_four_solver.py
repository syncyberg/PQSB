"""The search of the legacy lock with four components (legacy_four.py) on the solver: modes 7 and 8.

Mode 7, the nonce component. A job is one transaction at one locktime and a range of sequence numbers. z1 is the digest
of the whole script, z0 the one after the first separator; both take the sequence number, so each preimage is cut so
that the solver hashes only its end, as mode 5 does.

Mode 8, a subset component, at one transaction. z0 is the digest after the component's own separator, fixed. z1 is the
digest of the script from the first separator with the component's t_i chosen dummy-signature pushes deleted, chosen
among the entries not taken by an earlier component. A try is a subset by its rank: the positions in the script, in
lexicographic order (`unrank`). As mode 6, the job holds the script code, the offsets of the pushes, the hash state
before each of them and the end of the preimage that every subset shares; a thread tries runs of consecutive ranks.

Both modes test d = 2 (z0 - z1) mod n against the keys of the component's table (Lock.table(i)) as
legacy_scalars._lookup does, so a report is what Python finds. Every report is checked again in Python before it is
used. Only search_metal runs these modes today (solver/four.h holds the kernels for the CUDA build to share).
"""
import hashlib
import math
import os
import struct
import time

from . import legacy, legacy_scalars as ls, predicate as pr
from .legacy_solver import _digest_at, _done, _hits, _words
from .script import push, strip_separators
from .solver import MAGIC, SOLVER_DIR, _compress, _limbs, _run
from .tx import varint

N = pr.N
MODE_NONCE, MODE_SUBSET = 7, 8
PUSH = 10                                    # a dummy signature's push: 0x09 and its nine bytes
SEQ_END = 0xfffffff0                         # sequence numbers searched at one locktime, as legacy_four.search does
BATCH = {MODE_NONCE: 1 << 24, MODE_SUBSET: 1 << 24}    # tries a launch; the best of 2^20 to 2^24 on an M3 (docs/bench-macbook-metal.md)
RUN = 64                                     # ranks a thread tries in turn, mode 8: the best of 1 to 256 on an M3


def default_solver():
    """search_metal if it is built: the one build that runs modes 7 and 8 today."""
    path = os.path.join(SOLVER_DIR, 'search_metal')
    return path if os.path.exists(path) else None


def _sha(b):
    return hashlib.sha256(b)


# ---------------------------------------------------------------- ranks
def unrank(r, n, t):
    """The t positions (indices 0 .. n-1 in script order) of the subset of rank r, lexicographic."""
    out, x = [], 0
    for i in range(t):
        left = t - 1 - i
        while True:
            b = math.comb(n - 1 - x, left)
            if r < b: break
            r -= b; x += 1
        out.append(x); x += 1
    return out


def rank(c, n, t):
    """The rank of the positions c, ascending."""
    r, x = 0, 0
    for i, ci in enumerate(c):
        left = t - 1 - i
        while x < ci:
            r += math.comb(n - 1 - x, left); x += 1
        x += 1
    return r


# ---------------------------------------------------------------- the components' preimages
def _codes(lock):
    return strip_separators(lock.script), strip_separators(lock.script[lock.seps[0][1]:])


def nonce_digests(lock, pre, seq, locktime):
    """(z0, z1) of the nonce component at this sequence number: z1 over the whole script, z0 after the first separator."""
    codeX, codeY = _codes(lock)
    tl = pre.tail(seq, locktime)
    z1 = legacy._zint(_sha(pre.head + varint(len(codeX)) + codeX + tl))
    z0 = legacy._zint(_sha(pre.head + varint(len(codeY)) + codeY + tl))
    return z0, z1


def nonce_lookup(lock, pre, seq, locktime):
    """(j, e) of the scalar of vector 0 that passes at this sequence number, or None: legacy_scalars._lookup."""
    z0, z1 = nonce_digests(lock, pre, seq, locktime)
    keys, meta = lock.table(0)
    return ls._lookup(keys, meta, 2 * (z0 - z1) % N, *pr.bounds(lock.D[0]))


class Component:
    """Subset component i (1, 2 or 3) of a lock, for one transaction (its tail) and the entries taken by the components
    before it: the script code from the first separator, the offsets of the pushes still to choose from in script order
    (with the entry each one is), the prefix of z1's preimage, z0 and the table."""

    def __init__(self, lock, i, pre, tail, taken=()):
        a, b = lock.seps[i]
        self.lock, self.i, self.t, self.D = lock, i, lock.t[i - 1], lock.D[i]
        self.base = strip_separators(lock.script[a:])
        found = sorted((self.base.find(push(lock.J[e - 1])), e) for e in range(1, lock.K + 1) if e not in set(taken))
        assert all(p > 0 and self.base.count(push(lock.J[e - 1])) == 1 for p, e in found)
        self.pos, self.entry = [p for p, _ in found], [e for _, e in found]
        assert all(y - x >= PUSH for x, y in zip(self.pos, self.pos[1:]))
        self.n = len(self.pos)
        self.count = math.comb(self.n, self.t)
        self.prefix = pre.head + varint(len(self.base) - PUSH * self.t)
        self.tail = tail
        codeY = strip_separators(lock.script[b:])
        self.z0 = legacy._zint(_sha(pre.head + varint(len(codeY)) + codeY + tail))
        self.keys, self.meta = lock.table(i)

    def message(self, c):
        """The preimage of z1 for the positions c (indices into pos, ascending)."""
        out, at = bytearray(self.prefix), 0
        for k in sorted(c):
            out += self.base[at:self.pos[k]]; at = self.pos[k] + PUSH
        return bytes(out + self.base[at:] + self.tail)

    def lookup(self, c):
        """(j, e) of the scalar that passes for the positions c, or None: legacy_scalars._lookup."""
        z1 = legacy._zint(_sha(self.message(c)))
        return ls._lookup(self.keys, self.meta, 2 * (self.z0 - z1) % N, *pr.bounds(self.D))

    def subset(self, c):
        """The entries of the positions c, ascending, as Lock.script_sig takes them."""
        return sorted(self.entry[k] for k in c)


# ---------------------------------------------------------------- jobs
def _numbers(D, keys):
    a, L = pr.bounds(D)
    return _limbs(L) + _limbs(a - 1) + struct.pack('<I', len(keys)) + b''.join(_limbs(k) for k in keys)


def nonce_job(lock, pre, locktime, start, count):
    """Mode 7: sequence numbers start .. start + count - 1 at this locktime."""
    codeX, codeY = _codes(lock)
    rest = struct.pack('<I', 0) + pre.outs + struct.pack('<II', locktime, 1)
    keys, _ = lock.table(0)
    out = MAGIC + struct.pack('<IIQ', MODE_NONCE, start, count) + _numbers(lock.D[0], keys)
    return out + _digest_at(pre.head + varint(len(codeX)) + codeX, rest) + _digest_at(pre.head + varint(len(codeY)) + codeY, rest)


def _post(comp):
    """q, and the end of the preimage from q on, padded: the bytes every subset shares."""
    cofs, t = len(comp.prefix), comp.t
    end = comp.pos[-1] + PUSH                               # the end of the last push that may be deleted
    q = -(-(cofs + end - PUSH * t) // 64) * 64              # from here on, every subset's preimage is the same
    msg = comp.message(range(t))
    total = len(msg)
    padded = msg + b'\x80' + bytes((55 - total) % 64) + struct.pack('>Q', 8 * total)
    assert len(padded) % 64 == 0 and q < total and q - cofs + PUSH * t <= len(comp.base)
    return q, padded[q:]


def subset_job(comp, start, count):
    """Mode 8: ranks start .. start + count - 1 of one subset component."""
    cofs = len(comp.prefix)
    q, post = _post(comp)
    out = MAGIC + struct.pack('<IQQ', MODE_SUBSET, start, count) + _limbs(comp.z0) + _numbers(comp.D, comp.keys)
    out += struct.pack('<III', cofs, q, len(comp.base)) + comp.base
    out += struct.pack('<II', comp.n, comp.t) + b''.join(struct.pack('<I', p) for p in comp.pos)
    head = comp.prefix + comp.base
    s, at = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19], 0
    for p in comp.pos:                                      # the state at the block boundary before each push, in one pass
        cut = (cofs + p) // 64 * 64
        while at < cut:
            s = [(x + y) & 0xffffffff for x, y in zip(s, _compress(s, head[at:at + 64]))]; at += 64
        out += struct.pack('<8I', *s) + struct.pack('<I', cut)
    return out + struct.pack('<I', len(post) // 4) + _words(post)


# ---------------------------------------------------------------- runs
def _args(mode, max_hits, extra=()):
    return ['--max-hits', max_hits, '--batch', BATCH[mode], '--run', RUN] + list(extra)


def run_nonce(lock, pre, locktime, start, count, solver, max_hits=1, extra=()):
    """Sequence numbers reported by the solver, and (tries, seconds)."""
    lines = _run(solver, [nonce_job(lock, pre, locktime, start, count)], _args(MODE_NONCE, max_hits, extra))
    return _hits(lines, 'b'), _done(lines)


def run_subset(comp, start, count, solver, max_hits=1, extra=()):
    """Ranks reported by the solver, and (tries, seconds)."""
    lines = _run(solver, [subset_job(comp, start, count)], _args(MODE_SUBSET, max_hits, extra))
    return _hits(lines, 'r'), _done(lines)


def _first_subset(comp, solver, fig, log):
    """The first subset of a component that passes, checked in Python: (entries, j), or None if none does."""
    r0 = 0
    while r0 < comp.count:
        hits, (n, sec) = run_subset(comp, r0, comp.count - r0, solver)
        fig['subset_tries'][comp.i - 1] += n; fig['solver_seconds'][comp.i] += sec
        if not hits: return None
        c = unrank(hits[0], comp.n, comp.t)
        got = comp.lookup(c)
        if got: return comp.subset(c), got[0]
        if log: log(f'  subset component {comp.i}: a report at rank {hits[0]} that does not pass in Python: skipped')
        r0 = hits[0] + 1
    return None


def search(lock, outpoint, outputs, solver=None, log=print, locktime=500_000_000):
    """As legacy_four.search, on the solver: a sequence number that passes the nonce component, then a subset for each
    subset component in turn at that transaction; if one has none, the next sequence number. Every report is checked in
    Python. Returns (sequence, locktime, sol, figures)."""
    solver = solver or default_solver()
    if not solver: raise SystemExit('no solver for the legacy lock: run solver/build.sh on Apple silicon (search_metal)')
    pre = legacy._Pre(outpoint, outputs)
    fig = dict(nonce_tries=0, subset_tries=[0, 0, 0], nonces=0, seconds=0.0, solver_seconds=[0.0] * 4, solver=solver)
    t0 = time.time(); seq0 = 0
    while True:
        while True:                                          # a sequence number that passes the nonce component
            hits, (n, sec) = run_nonce(lock, pre, locktime, seq0, SEQ_END - seq0, solver)
            fig['nonce_tries'] += n; fig['solver_seconds'][0] += sec
            if hits:
                seq, got = hits[0], nonce_lookup(lock, pre, hits[0], locktime)
                if got: break
                if log: log(f'  a report at sequence {seq} that does not pass in Python: skipped')
                seq0 = seq + 1
            else:
                seq0 = SEQ_END
            if seq0 >= SEQ_END: seq0, locktime = 0, locktime + 1
        fig['nonces'] += 1
        tl = pre.tail(seq, locktime)
        picks, subs, taken = [got[0]], [], set()
        for i in (1, 2, 3):
            found = _first_subset(Component(lock, i, pre, tl, taken), solver, fig, log)
            if found is None: break
            subs.append(found[0]); picks.append(found[1]); taken |= set(found[0])
        if len(subs) == 3:
            fig['seconds'] = time.time() - t0
            return seq, locktime, dict(pick=picks, subs=subs), fig
        if log: log(f'  repetition {len(subs) + 1} has no passing subset at this nonce: the next one')
        seq0 = seq + 1


def rates(lock, solver, tries=None):
    """The solver's tries a second for each component of this lock, over a fixed number of tries from the start:
    {'nonce': (tries, seconds), 'subset 1': ..., 'subset 2': ..., 'subset 3': ...}. The subset components are taken at
    one transaction with the entries of the components before them taken, as a search sees them."""
    tries = tries or {'nonce': 1 << 30, 'subset 1': 1 << 28, 'subset 2': 1 << 28, 'subset 3': 1 << 28}
    pre = legacy._Pre((os.urandom(32).hex(), 0), [(100_000, b'\x00\x14' + bytes(20))])
    out = {}
    _, out['nonce'] = run_nonce(lock, pre, 500_000_000, 0, min(tries['nonce'], SEQ_END), solver, 1 << 30, ['--limit', tries['nonce']])
    tl, taken = pre.tail(7, 500_000_000), set()
    for i in (1, 2, 3):
        comp = Component(lock, i, pre, tl, taken)
        _, out[f'subset {i}'] = run_subset(comp, 0, comp.count, solver, 1 << 30, ['--limit', tries[f'subset {i}']])
        taken |= set(comp.subset(range(comp.t)))
    return out
