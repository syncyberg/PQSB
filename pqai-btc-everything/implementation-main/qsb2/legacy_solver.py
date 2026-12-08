"""The legacy lock's search on the solver in solver/ (GPU, or the CPU build of the same code): modes 5 and 6.

Mode 5, the transaction-only component. A job is one transaction at one locktime and a range of sequence numbers.
Both of the component's digests take the sequence number: each preimage is cut so that the solver hashes only its end,
from the block that holds the sequence number, as the P2WSH jobs are cut at the locktime.

Mode 6, a subset component. For a transaction z0 is fixed, and z1 hashes the script code after the component's first
separator with 7 of its 150 dummy-signature pushes deleted. A try is a subset, by rank: the 7 positions in the script,
in lexicographic order (`unrank`). The job holds the script code, the offsets of the 150 pushes, the hash state before
each of them, and the end of the preimage from the first block where all 7 deletions lie behind, which every subset
shares. It may carry several nonces of the transaction, which differ only in the last blocks: `search` tries the first
subset component at 4 nonces at once (8 at D = 55 and below).

Every report is checked again in Python before it is used: the solver finds, Python decides.
"""
import math
import os
import struct
import time

from . import legacy, predicate as pr
from .legacy import ENTRIES, PICKS, N
from .script import push, strip_separators
from .solver import MAGIC, _compress, _limbs, _run, default_solver, is_cpu, sha256_midstate
from .tx import varint

MODE_NONCE, MODE_SUBSET = 5, 6
PUSH = 10                                    # a dummy signature's push: 0x09 and its nine bytes
SUBSETS = math.comb(ENTRIES, PICKS)          # 294,109,729,200
SEQ_END = 0xfffffff0                         # sequence numbers searched at one locktime, as legacy.search does
NONCES_MAX, NONCE_BLOCKS = 8, 4              # mode 6: nonces a job may carry, and the last blocks in which they may differ
GPU_BATCH = {MODE_NONCE: 1 << 24, MODE_SUBSET: 1 << 24}     # tries a launch: near full load on an RTX 5090 (docs/legacy.md)


def nonce_batch(lock):
    """Nonces the first subset component tries at once in `search`: 4, or 8 where a nonce often has no passing subset
    (D = 55 and below). The best numbers in simulations of the search with the rates measured on an RTX 5090."""
    return 8 if lock.D[1] <= 55 else 4


# ---------------------------------------------------------------- the predicate, in Python
def passes(z0, z1, s0, D):
    """The component's test: d = 2 (z0 - z1), and t = d + e for e = s0 or n - s0 gives u of exactly D bytes."""
    a, L = pr.bounds(D)
    d = 2 * (z0 - z1) % N
    for e in (s0, N - s0):
        t = (d + e) % N
        if a <= min(t, N - t) <= L: return True
    return False


def unrank(r):
    """The 7 positions (indices 0..149 in script order) of the subset of rank r, lexicographic."""
    out, x = [], 0
    for i in range(PICKS):
        left = PICKS - 1 - i
        while True:
            b = math.comb(ENTRIES - 1 - x, left)
            if r < b: break
            r -= b; x += 1
        out.append(x); x += 1
    return out


def rank(c):
    """The rank of the positions c, ascending."""
    r, x = 0, 0
    for i, ci in enumerate(c):
        left = PICKS - 1 - i
        while x < ci:
            r += math.comb(ENTRIES - 1 - x, left); x += 1
        x += 1
    return r


# ---------------------------------------------------------------- the two components' preimages
class Component:
    """A subset component of a lock, for one transaction: its script code, the offsets of its dummy-signature pushes
    in script order (with the entry j each one is), the head and tail of the preimage, and z0."""

    def __init__(self, lock, comp, pre, tail):
        a, b = lock.seps[comp + 1]
        self.lock, self.comp, self.s0, self.D = lock, comp, comp + 2, lock.D[comp + 1]
        self.base = strip_separators(lock.script[a:])
        found = sorted((self.base.find(push(lock.J[comp][j - 1])), j) for j in range(1, ENTRIES + 1))
        assert all(p > 0 and self.base.count(push(lock.J[comp][j - 1])) == 1 for p, j in found)
        self.pos, self.entry = [p for p, _ in found], [j for _, j in found]
        assert all(y - x >= PUSH for x, y in zip(self.pos, self.pos[1:]))
        self.prefix = pre.head + varint(len(self.base) - PUSH * PICKS)
        self.tail = tail
        codeY = strip_separators(lock.script[b:])
        self.z0 = legacy._zint(_sha(pre.head + varint(len(codeY)) + codeY + tail))

    def message(self, c):
        """The preimage of z1 for the positions c (indices into pos, ascending)."""
        out, at = bytearray(self.prefix), 0
        for i in sorted(c):
            out += self.base[at:self.pos[i]]; at = self.pos[i] + PUSH
        return bytes(out + self.base[at:] + self.tail)

    def z1(self, c):
        return legacy._zint(_sha(self.message(c)))

    def subset(self, c):
        """The entries j of the positions c, as legacy.Lock.script_sig takes them."""
        return sorted(self.entry[i] for i in c)


def _sha(b):
    import hashlib
    return hashlib.sha256(b)


def _codes(lock):
    a0, b0 = lock.seps[0]
    return strip_separators(lock.script[a0:]), strip_separators(lock.script[b0:])


def nonce_digests(lock, pre, seq, locktime):
    """(z0, z1) of the transaction-only component at this nonce."""
    codeX, codeY = _codes(lock)
    tl = pre.tail(seq, locktime)
    z1 = legacy._zint(_sha(pre.head + varint(len(codeX)) + codeX + tl))
    z0 = legacy._zint(_sha(pre.head + varint(len(codeY)) + codeY + tl))
    return z0, z1


# ---------------------------------------------------------------- jobs
def _digest_at(prefix, rest):
    """One digest whose four variable bytes (the sequence number, zero here) start right after `prefix`: the hash state
    before the block that holds them, the rounds of that block in front of them, and the end of the preimage."""
    full = prefix + rest
    cut = len(prefix) // 64 * 64
    at = len(prefix) - cut
    if len(full) - cut > 119:
        raise ValueError('the end of the preimage is too long for the solver: one output, its script at most 34 bytes')
    mid = sha256_midstate(full[:cut])
    return (struct.pack('<8I', *mid) + struct.pack('<QII', len(full), len(full) - cut, at)
            + struct.pack('<8I', *_compress(mid, full[cut:cut + 64], at // 4)) + full[cut:])


def _numbers(D, s0):
    a, L = pr.bounds(D)
    return _limbs(L) + _limbs(a - 1) + _limbs(s0) + _limbs(N - s0)


def nonce_job(lock, pre, locktime, start, count):
    """Mode 5: sequence numbers start .. start + count - 1 at this locktime."""
    codeX, codeY = _codes(lock)
    rest = struct.pack('<I', 0) + pre.outs + struct.pack('<II', locktime, 1)
    out = MAGIC + struct.pack('<IIQ', MODE_NONCE, start, count) + _numbers(lock.D[0], 1)
    return out + _digest_at(pre.head + varint(len(codeX)) + codeX, rest) + _digest_at(pre.head + varint(len(codeY)) + codeY, rest)


def _post(comp):
    """q, and the end of the preimage from q on, padded: the bytes every subset shares."""
    cofs = len(comp.prefix)
    end = comp.pos[-1] + PUSH                               # the end of the run of dummy-signature pushes
    q = -(-(cofs + end - PUSH * PICKS) // 64) * 64          # from here on, every subset's preimage is the same
    msg = comp.message(range(PICKS))                        # any subset: the bytes from q on are shared
    total = len(msg)
    padded = msg + b'\x80' + bytes((55 - total) % 64) + struct.pack('>Q', 8 * total)
    assert len(padded) % 64 == 0 and q < total and q - cofs + PUSH * PICKS <= len(comp.base)
    return q, padded[q:]


def _words(b):
    return b''.join(struct.pack('<I', w) for w in struct.unpack(f'>{len(b) // 4}I', b))


def subset_job(comp, start, count, nonces=()):
    """Mode 6: ranks start .. start + count - 1 of one subset component. `nonces`: the same component at other nonces of
    the transaction (Components with other tails). Each subset is then tried at every nonce: the preimages differ only
    in their last blocks, which the solver hashes once a nonce, and a hit names its nonce (0 is `comp`)."""
    cofs = len(comp.prefix)
    q, post = _post(comp)
    out = MAGIC + struct.pack('<IQQ', MODE_SUBSET, start, count) + _limbs(comp.z0) + _numbers(comp.D, comp.s0)
    out += struct.pack('<III', cofs, q, len(comp.base)) + comp.base
    out += struct.pack('<I', ENTRIES) + b''.join(struct.pack('<I', p) for p in comp.pos)
    head = comp.prefix + comp.base
    s, at = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19], 0
    for p in comp.pos:                                      # the state at the block boundary before each push, in one pass
        cut = (cofs + p) // 64 * 64
        while at < cut:
            s = [(x + y) & 0xffffffff for x, y in zip(s, _compress(s, head[at:at + 64]))]; at += 64
        out += struct.pack('<8I', *s) + struct.pack('<I', cut)
    out += struct.pack('<I', len(post) // 4) + _words(post)
    if not nonces: return out + struct.pack('<I', 1)
    if len(nonces) + 1 > NONCES_MAX: raise ValueError(f'at most {NONCES_MAX} nonces in a job')
    posts = []
    for other in nonces:
        assert other.lock is comp.lock and other.comp == comp.comp and other.prefix == comp.prefix
        q2, p2 = _post(other)
        assert q2 == q and len(p2) == len(post)
        posts.append(p2)
    blocks = len(post) // 64
    v_blk = min((next((i for i in range(blocks) if p2[64 * i:64 * i + 64] != post[64 * i:64 * i + 64]), blocks)
                 for p2 in posts))
    if blocks - v_blk > NONCE_BLOCKS: raise ValueError('the nonces differ in too many blocks for the solver')
    out += struct.pack('<II', len(nonces) + 1, v_blk)
    for other, p2 in zip(nonces, posts):
        assert p2[:64 * v_blk] == post[:64 * v_blk]
        out += _limbs(other.z0) + _words(p2[64 * v_blk:])
    return out


# ---------------------------------------------------------------- runs
def _args(solver, mode, max_hits):
    return ['--max-hits', max_hits] + ([] if is_cpu(solver) else ['--batch', GPU_BATCH[mode]])


def _done(lines):
    for line in lines:
        if line and line[0] == 'DONE':
            d = dict(w.split('=') for w in line[1:]); return int(d['searched']), float(d['seconds'])
    return 0, 0.0


def _hits(lines, key):
    return [int(dict(w.split('=') for w in line[1:])[key]) for line in lines if line and line[0] == 'HIT']


def run_nonce(lock, pre, locktime, start, count, solver, max_hits=1, extra=()):
    """Sequence numbers reported by the solver, and (tries, seconds)."""
    lines = _run(solver, [nonce_job(lock, pre, locktime, start, count)], _args(solver, MODE_NONCE, max_hits) + list(extra))
    return _hits(lines, 'b'), _done(lines)


def run_subset(comp, start, count, solver, max_hits=1, extra=(), nonces=()):
    """Ranks reported by the solver, and (tries, seconds). With further nonces (`subset_job`), (rank, nonce) pairs."""
    lines = _run(solver, [subset_job(comp, start, count, nonces)], _args(solver, MODE_SUBSET, max_hits) + list(extra))
    if nonces:
        return [(int(d['r']), int(d['v'])) for d in (dict(w.split('=') for w in line[1:]) for line in lines
                                                     if line and line[0] == 'HIT')], _done(lines)
    return _hits(lines, 'r'), _done(lines)


def _subset_passes(comp, r):
    pos = unrank(r); z1 = comp.z1(pos)
    e = pr.sign_of(comp.z0, z1, comp.s0, comp.D)
    return bool(e and pr.items(comp.z0, z1, comp.s0, e))


def _first_subset(comp, solver, fig, log):
    """The first subset of a component that passes, checked in Python; None if there is none."""
    c, r0 = comp.comp, 0
    while r0 < SUBSETS:
        hits, (n, sec) = run_subset(comp, r0, SUBSETS - r0, solver)
        fig['subset_tries'][c] += n; fig['solver_seconds'][c + 1] += sec
        if not hits: return None
        if _subset_passes(comp, hits[0]): return comp.subset(unrank(hits[0]))
        if log: log(f'  subset component {c + 1}: a report at rank {hits[0]} that does not pass in Python: skipped')
        r0 = hits[0] + 1
    return None


def search(lock, outpoint, outputs, solver=None, log=print, locktime=500_000_000, batch=None):
    """The legacy lock's search on the solver. As legacy.search does on every core: nonces for the transaction-only
    component, then a subset for each subset component; if a component has no subset at a nonce, other nonces. Here the
    first subset component tries `batch` nonces at once: a subset's preimages at several nonces differ only in their
    last blocks, so a try of all of them costs little more than a try of one, and the first hit picks the nonce. The
    second subset component is then searched at that nonce alone. Every report is checked in Python.
    Returns (sequence, locktime, subset 1, subset 2, figures)."""
    solver = solver or default_solver()
    if not solver: raise SystemExit('no solver: run solver/build.sh')
    batch = batch or nonce_batch(lock)
    if not 1 <= batch <= NONCES_MAX: raise ValueError(f'batch: 1 to {NONCES_MAX} nonces')
    pre = legacy._Pre(outpoint, outputs)
    fig = dict(nonce_tries=0, subset_tries=[0, 0], nonces=0, seconds=0.0, solver_seconds=[0.0, 0.0, 0.0], solver=solver,
               batch=batch)
    t0 = time.time(); seq0 = 0
    while True:
        pending = []                                          # nonces that pass the transaction-only component
        while len(pending) < batch:
            hits, (n, sec) = run_nonce(lock, pre, locktime, seq0, SEQ_END - seq0, solver, batch - len(pending))
            fig['nonce_tries'] += n; fig['solver_seconds'][0] += sec
            for sq in hits:
                z0, z1 = nonce_digests(lock, pre, sq, locktime)
                e = pr.sign_of(z0, z1, 1, lock.D[0])
                if e and pr.items(z0, z1, 1, e): pending.append((sq, locktime))
                elif log: log(f'  a report at sequence {sq} that does not pass in Python: skipped')
            seq0 = (hits[-1] + 1) if hits else SEQ_END
            if seq0 >= SEQ_END: seq0, locktime = 0, locktime + 1
        fig['nonces'] += len(pending)
        comps = [Component(lock, 0, pre, pre.tail(sq, lt)) for sq, lt in pending]
        r0 = 0
        while comps and r0 < SUBSETS:                         # the first subset component, at every pending nonce
            hits, (n, sec) = run_subset(comps[0], r0, SUBSETS - r0, solver, nonces=comps[1:])
            if len(comps) == 1: hits = [(r, 0) for r in hits]
            fig['subset_tries'][0] += n; fig['solver_seconds'][1] += sec
            if not hits: break
            r, v = hits[0]
            if not _subset_passes(comps[v], r):
                if log: log(f'  subset component 1: a report at rank {r} that does not pass in Python: skipped')
                r0 = r + 1; continue
            got2 = _first_subset(Component(lock, 1, pre, comps[v].tail), solver, fig, log)
            if got2 is not None:
                (sq, lt), got1 = pending[v], comps[v].subset(unrank(r))
                fig['seconds'] = time.time() - t0
                return sq, lt, got1, got2, fig
            if log: log('  no subset of the second component at this nonce: the other nonces')
            del pending[v], comps[v]
            r0 = r                                            # another nonce may pass at this same rank
        if log: log('  no subset for these nonces: the next ones')


def rates(lock, solver, tries=None):
    """Tries a second of the solver for each component, over a fixed number of tries at D = 55 (few hits)."""
    gpu = not is_cpu(solver)
    tries = tries or ({'nonce': 1 << 32, 'subset 1': 1 << 30, 'subset 2': 1 << 31} if gpu else
                      {'nonce': 1 << 24, 'subset 1': 1 << 18, 'subset 2': 1 << 19})
    strict = legacy.Lock((55, 55, 55), lock.openings)
    pre = legacy._Pre((os.urandom(32).hex(), 0), [(100_000, b'\x00\x14' + bytes(20))])
    tl = pre.tail(1, 500_000_000)
    out = {}
    _, (n, s) = run_nonce(strict, pre, 500_000_000, 0, min(tries['nonce'], SEQ_END), solver, 1 << 30, ['--limit', tries['nonce']])
    out['nonce'] = (n, s)
    for c, name in ((0, 'subset 1'), (1, 'subset 2')):
        _, (n, s) = run_subset(Component(strict, c, pre, tl), 0, SUBSETS, solver, 1 << 30, ['--limit', tries[name]])
        out[name] = (n, s)
    return out
