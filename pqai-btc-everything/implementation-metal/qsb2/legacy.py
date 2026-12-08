"""Parts of the legacy lock that legacy_scalars.py builds on: the spend transaction and its digests, FindAndDelete, the
dummy signatures and their keys, and a model of the stack.

It also holds an earlier, simpler legacy lock: three components, each tested against one public scalar, and tables of
150 entries opening 7. The solver's legacy modes 5 and 6 (legacy_solver.py) search that lock, and tests/run.py uses it
to check those modes against Python. They are the base of a GPU search for the lock with committed scalars. It is not
offered as a lock to use.
"""
import hashlib
import math
import multiprocessing
import os
import struct
import time

from . import ecc, predicate as pr
from .script import (OP_0, OP_TRUE, OP_DUP, OP_OVER, OP_PICK, OP_ROLL, OP_SWAP, OP_SIZE, OP_EQUALVERIFY, OP_ADD, OP_MIN,
                     OP_HASH160, OP_CODESEPARATOR, OP_CHECKSIGVERIFY, OP_CHECKMULTISIGVERIFY, push, num, hash160,
                     count_ops, strip_separators, find_and_delete, parse)
from .tx import Tx, Input, varint

N = ecc.N
OP_9 = 0x59
ENTRIES, PICKS, OFFSET2 = 150, 7, 286          # entries and opened entries of a subset component; u of the second
SIGMA = {i: ecc.der(pr.r, i) for i in (1, 2, 3)}
assert all(len(x) == 29 for x in SIGMA.values())


def dummy_signatures():
    """300 distinct nine-byte signatures (x, y) with x a curve x-coordinate below 128, type ALL. Public."""
    xs = [x for x in range(1, 128) if ecc.lift_x(x)]
    out = [bytes([0x30, 0x06, 0x02, 0x01, xs[i % len(xs)], 0x02, 0x01, i // len(xs) + 1, 1]) for i in range(2 * ENTRIES)]
    assert len(set(out)) == 2 * ENTRIES
    return out[:ENTRIES], out[ENTRIES:]


class Lock:
    picks = PICKS                                 # openings of each subset component
    layout = 'public scalars'

    def __init__(self, D, openings):
        """D: the exact length of T in each component, (D0, D1, D2). openings: two lists of 150 byte strings, entry j at
        index j - 1."""
        self.D = tuple(D)
        if len(self.D) != 3 or not all(55 <= d <= 59 for d in self.D): raise ValueError('three lengths from 55 to 59')
        self.openings = [list(o) for o in openings]
        assert all(len(o) == ENTRIES for o in self.openings)
        self.coms = [[hash160(x) for x in o] for o in self.openings]
        self.J = list(dummy_signatures())
        self.build()

    @classmethod
    def generate(cls, D):
        return cls(D, [[os.urandom(32) for _ in range(ENTRIES)] for _ in range(2)])

    def build(self):
        s = bytearray()
        op = lambda *o: s.extend(bytes(o))
        s += push(SIGMA[1]); op(OP_SWAP, OP_CODESEPARATOR); a0 = len(s)
        op(OP_OVER); s += num(3); op(OP_PICK, OP_CHECKSIGVERIFY)
        s += num(3); op(OP_PICK, OP_SIZE); s += num(self.D[0]); op(OP_EQUALVERIFY)
        op(OP_OVER, OP_CHECKSIGVERIFY, OP_CODESEPARATOR); b0 = len(s)
        op(OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY)
        self.component_bytes = [len(s)]
        self.seps = [(a0, b0)]                       # where each component's two digests begin
        for c, u in ((0, 0), (1, OFFSET2)):
            start = len(s)
            s += push(SIGMA[c + 2]); op(OP_CODESEPARATOR); a = len(s)
            for j in range(ENTRIES, 0, -1): s += push(self.coms[c][j - 1])
            for j in range(ENTRIES, 0, -1): s += push(self.J[c][j - 1])
            op(OP_0); s += num(301); op(OP_PICK)
            for j in range(PICKS):
                s += num(303 + u - j); op(OP_ROLL)
                s += num(151); op(OP_MIN)
                op(OP_DUP); s += num(151 - j); op(OP_ADD, OP_ROLL)
                s += num(310 + u - 2 * j); op(OP_ROLL)
                op(OP_HASH160, OP_EQUALVERIFY)
                op(OP_ROLL)
            s += num(305 + u); op(OP_PICK, OP_SIZE); s += num(self.D[c + 1]); op(OP_EQUALVERIFY)
            op(OP_9); s += num(306 + u); op(OP_PICK)
            for k in range(PICKS): s += num(299 + u + k); op(OP_ROLL)
            s += num(306 + u); op(OP_PICK)
            op(OP_9, OP_CHECKMULTISIGVERIFY, OP_CODESEPARATOR); b = len(s)
            s += num(289 + u); op(OP_ROLL)
            s += num(289 + u); op(OP_ROLL)
            s += num(288); op(OP_ROLL)
            s += num(289 + u); op(OP_ROLL)
            op(OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY)
            self.seps.append((a, b)); self.component_bytes.append(len(s) - start)
        op(OP_TRUE)
        self.script = bytes(s)

    def ops(self):
        return count_ops(self.script)

    # ---- figures
    def figures(self):
        """(log2 signing trials, theta of the first subset component, log2 forgery work)."""
        m = math.comb(ENTRIES, self.picks)
        p = [pr.p_exact(self.D[i], i + 1) for i in range(3)]
        th = [-math.expm1(m * math.log1p(-x)) for x in p[1:]]
        sign = (1 + 1 / th[0] + 1 / (th[0] * th[1])) / p[0]
        forge = math.prod(pr.p_upto(self.D[i], i + 1) for i in range(3))
        return math.log2(sign), th[0], -math.log2(forge)

    # ---- the witness: the scriptSig, the second subset component's group at the bottom
    def script_sig(self, tx, sub1, sub2):
        sc = self.script
        z = lambda at, dele=(): tx.legacy_digest(0, strip_separators(_delete(sc[at:], dele)))
        a0, b0 = self.seps[0]
        z0, z1 = z(b0), z(a0)
        T, A, B = pr.items(z0, z1, 1, pr.sign_of(z0, z1, 1, self.D[0]))
        groups = []
        for c, sub in ((0, sub1), (1, sub2)):
            a, b = self.seps[c + 1]
            sel = [self.J[c][j - 1] for j in sub]
            z1, z0 = z(a, sel), z(b)
            e = pr.sign_of(z0, z1, c + 2, self.D[c + 1])
            got = pr.items(z0, z1, c + 2, e) if e else None
            if got is None: raise ValueError(f'subset component {c + 1}: this subset does not pass')
            Tc, Ac, Bc = got
            left, idx = list(range(1, ENTRIES + 1)), []
            for it, j in enumerate(sub):
                idx.append(it + 2 + left.index(j)); left.remove(j)
            pubs = [_dummy_key(x, z1) for x in sel]
            g = [push(Tc), push(Ac), push(Bc)] + [push(x) for x in reversed(pubs)]
            g += [push(self.openings[c][j - 1]) for j in reversed(sub)] + [num(i) for i in reversed(idx)]
            groups.append(g)
        return b''.join(groups[1] + groups[0] + [push(T), push(A), push(B)])


def _delete(code, sigs):
    for s in sigs: code = find_and_delete(code, s)
    return code


def _dummy_key(sig, z):
    """The key under which a nine-byte dummy signature verifies at digest z."""
    x, y = sig[4], sig[7]
    Q = ecc.mul(ecc.inv(x), ecc.add(ecc.mul(y, ecc.lift_x(x)), ecc.neg(ecc.mul(z))))
    assert ecc.verify(Q, z % N, x, y)
    return ecc.compress(Q)


# ---------------------------------------------------------------- a model of the stack, for the lock with committed scalars
class _Stack:
    """A model of the stack as labels, bottom first, from which every depth the script names is read."""

    def __init__(self, labels):
        self.s = list(labels)

    def depth(self, x):
        return len(self.s) - 1 - self.s.index(x)

    def push(self, x):
        self.s.append(x)

    def roll(self, x):
        d = self.depth(x); self.s.append(self.s.pop(len(self.s) - 1 - d)); return d

    def pick(self, x, copy):
        d = self.depth(x); self.s.append(copy); return d

    def pop(self, n):
        out = self.s[len(self.s) - n:]; del self.s[len(self.s) - n:]; return out


# ---------------------------------------------------------------- the transaction and the search
def spend_tx(outpoint, seq, locktime, outputs):
    """Version 1, one input: the lock. The nonce is the sequence number and the locktime, a time in the past."""
    tx = Tx(1, locktime)
    tx.inputs.append(Input(outpoint[0], outpoint[1], seq))
    tx.outputs = list(outputs)
    return tx


class _Pre:
    """A legacy preimage for the lock's only input, cut at the script: a head, the script, then a tail."""

    def __init__(self, outpoint, outputs):
        t = spend_tx(outpoint, 0, 0, outputs)
        self.head = struct.pack('<i', 1) + b'\x01' + t.inputs[0].outpoint()
        self.outs = varint(len(outputs)) + t.outputs_bytes()

    def state(self, code_len):
        return hashlib.sha256(self.head + varint(code_len))

    def tail(self, seq, locktime):
        return struct.pack('<I', seq) + self.outs + struct.pack('<II', locktime, 1)


def _zint(h):
    return int.from_bytes(hashlib.sha256(h.digest()).digest(), 'big')


_W = {}


class _Stop(Exception):
    pass


def _init(state):
    _W.update(state)


def _search_nonce(args):
    """The transaction-only component: sequence numbers seq0, seq0 + step, ... at one locktime."""
    seq0, step, count, locktime = args
    hX, hY, D, outs = _W['hX'], _W['hY'], _W['D0'], _W['outs']
    a, L = pr.bounds(D)
    hi, lo = L.bit_length(), a.bit_length() - 1
    rest = outs + struct.pack('<II', locktime, 1)
    sha, pack = hashlib.sha256, struct.Struct('<I').pack
    seq = seq0
    for i in range(count):
        tl = pack(seq) + rest
        x = hX.copy(); x.update(tl); y = hY.copy(); y.update(tl)
        z1 = int.from_bytes(sha(x.digest()).digest(), 'big'); z0 = int.from_bytes(sha(y.digest()).digest(), 'big')
        d = 2 * (z0 - z1) % N
        for e in (1, N - 1):
            t = (d + e) % N
            u = t if t <= N - t else N - t
            if u >> hi == 0 and u >> lo != 0: return seq, i + 1
        seq += step
    return None, count


def _search_subset(args):
    """A subset component: all subsets whose first chosen dummy signature, in script order, is at position c0."""
    comp, c0 = args[:2]
    limit = args[2] if len(args) > 2 else None
    q = _W['sub'][comp]
    base, pos, z0, s0, D, tl, h0 = q['base'], q['pos'], q['z0'], q['s0'], q['D'], q['tail'], q['h0']
    picks = q['picks']
    a, L = pr.bounds(D)
    hi, lo = L.bit_length(), a.bit_length() - 1
    n = len(pos); sha = hashlib.sha256; tries = 0; found = None

    def test(h):
        nonlocal tries
        tries += 1
        if limit and tries > limit: raise _Stop
        z1 = int.from_bytes(sha(h.digest()).digest(), 'big')
        d = 2 * (z0 - z1) % N
        for e in (s0, N - s0):
            t = (d + e) % N
            u = t if t <= N - t else N - t
            if u >> hi == 0 and u >> lo != 0: return True
        return False

    def rec(depth, start, h, cursor, chosen):
        nonlocal found
        if depth == picks - 1:
            for c in range(start, n):
                p = pos[c][0]; h.update(base[cursor:p]); cursor = p
                x = h.copy(); x.update(base[p + 10:]); x.update(tl)
                if test(x):
                    found = chosen + [pos[c][1]]; return True
            return False
        for c in range(start, n - (picks - 1 - depth)):
            p = pos[c][0]; h2 = h.copy(); h2.update(base[cursor:p])
            if rec(depth + 1, c + 1, h2, p + 10, chosen + [pos[c][1]]): return True
        return False

    p = pos[c0][0]; h = h0.copy(); h.update(base[:p])
    try: rec(1, c0 + 1, h, p + 10, [pos[c0][1]])
    except _Stop: tries -= 1
    return found, tries


def _subset_state(lock, comp, pre, tl):
    a, b = lock.seps[comp + 1]
    base = strip_separators(lock.script[a:])
    pos = sorted((base.find(push(lock.J[comp][j - 1])), j) for j in range(1, ENTRIES + 1))
    assert all(p > 0 and base.count(push(lock.J[comp][j - 1])) == 1 for p, j in pos)
    codeY = strip_separators(lock.script[b:]); hz = pre.state(len(codeY)); hz.update(codeY); hz.update(tl)
    return dict(base=bytes(base), pos=pos, z0=_zint(hz), s0=comp + 2, D=lock.D[comp + 1], tail=tl,
                h0=pre.state(len(base) - 10 * lock.picks), picks=lock.picks)


def search(lock, outpoint, outputs, workers=None, log=print, locktime=500_000_000):
    """A nonce and two subsets, on every core. Returns (sequence, locktime, subset 1, subset 2, figures)."""
    workers = workers or os.cpu_count() or 1
    pre = _Pre(outpoint, outputs)
    codeX = strip_separators(lock.script[lock.seps[0][0]:]); codeY = strip_separators(lock.script[lock.seps[0][1]:])
    hX = pre.state(len(codeX)); hX.update(codeX); hY = pre.state(len(codeY)); hY.update(codeY)
    ctx = multiprocessing.get_context('fork')
    fig = dict(nonce_tries=0, subset_tries=[0, 0], nonces=0, seconds=0.0)
    t0 = time.time(); seq0 = 0
    while True:
        with ctx.Pool(workers, _init, ({'hX': hX, 'hY': hY, 'D0': lock.D[0], 'outs': pre.outs},)) as pool:
            chunk = 1 << 16; seq = None
            while seq is None:
                for s, tries in pool.map(_search_nonce, [(seq0 + w, workers, chunk, locktime) for w in range(workers)]):
                    fig['nonce_tries'] += tries
                    if s is not None and (seq is None or s < seq): seq = s
                seq0 += workers * chunk
                if seq0 >= 0xfffffff0: seq0, locktime = 0, locktime + 1
        fig['nonces'] += 1
        tl = pre.tail(seq, locktime)
        sols = []
        for comp in (0, 1):
            q = _subset_state(lock, comp, pre, tl)
            found = None
            with ctx.Pool(workers, _init, ({'sub': {comp: q}},)) as pool:
                for got, tries in pool.imap_unordered(_search_subset, [(comp, c0) for c0 in range(ENTRIES - lock.picks + 1)]):
                    fig['subset_tries'][comp] += tries
                    if got and found is None:
                        found = got; pool.terminate(); break
            if found is None: break
            sols.append(sorted(found))
        if len(sols) == 2: break
        if log: log('  no subset for this nonce: the next one')
        seq0 = seq + 1
    fig['seconds'] = time.time() - t0
    return seq, locktime, sols[0], sols[1], fig


def rates(lock, tries=200_000):
    """Tries a second of each component's search, on one process and on all."""
    outpoint, outputs = (os.urandom(32).hex(), 0), [(100_000, b'\x00\x14' + bytes(20))]
    pre = _Pre(outpoint, outputs)
    codeX = strip_separators(lock.script[lock.seps[0][0]:]); codeY = strip_separators(lock.script[lock.seps[0][1]:])
    hX = pre.state(len(codeX)); hX.update(codeX); hY = pre.state(len(codeY)); hY.update(codeY)
    tl = pre.tail(1, 500_000_000)
    state = {'hX': hX, 'hY': hY, 'D0': 55, 'outs': pre.outs, 'sub': {c: _subset_state(lock, c, pre, tl) for c in (0, 1)}}
    for c in (0, 1): state['sub'][c]['D'] = 55                    # a strict length: no hit stops the count early
    ctx = multiprocessing.get_context('fork'); W = os.cpu_count() or 1
    out = {}
    for name, fn, job in (('nonce', _search_nonce, lambda w: (w, W, tries, 500_000_000)),
                          ('subset 1', _search_subset, lambda w: (0, w, tries)),
                          ('subset 2', _search_subset, lambda w: (1, w, tries))):
        _init(state); t = time.time(); _, n1 = fn(job(0)); one = n1 / (time.time() - t)
        with ctx.Pool(W, _init, (state,)) as pool:
            t = time.time(); n = sum(x[1] for x in pool.map(fn, [job(w) for w in range(W)])); allr = n / (time.time() - t)
        out[name] = (one, allr)
    return out, W


def expected_tries(D, picks=PICKS):
    """(nonce tries, subset 1 tries, subset 2 tries) to sign, all three components at length D. A table search costs
    theta / p tries on average: it stops at its first hit or after all m subsets."""
    m = math.comb(ENTRIES, picks)
    p0, p1, p2 = (pr.p_exact(D, s) for s in (1, 2, 3))
    th1, th2 = (-math.expm1(m * math.log1p(-p)) for p in (p1, p2))
    nonce = 1 / (p0 * th1 * th2)
    return nonce, nonce * p0 * th1 / p1, nonce * p0 * th1 * th2 / p2


def to_json(lock, network):
    return dict(lock='legacy', network=network, D=list(lock.D), picks=lock.picks,
                openings=[[x.hex() for x in o] for o in lock.openings], script=lock.script.hex(), spent_by=None)


def from_json(d):
    lock = Lock(d['D'], [[bytes.fromhex(x) for x in o] for o in d['openings']])
    if lock.script.hex() != d['script']: raise ValueError('the openings do not give the script of this file')
    return lock
