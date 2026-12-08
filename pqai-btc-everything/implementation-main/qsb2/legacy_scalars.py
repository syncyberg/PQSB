"""The legacy lock with committed scalars: the three components of the lock with public scalars (legacy.py), each
tested against secret scalars.

The lock with public scalars tests each component's digests against a public scalar s0 = 1, 2 or 3. Here the
distance test of the P2WSH lock comes back: one list of secret scalars s_1 .. s_N, committed in the script as
C_j = HASH160(Sigma_j) with Sigma_j = (r, s_j), as in the P2WSH lock. Each component opens one of them, each opening
used once. The two subset components keep their own secrets u, a table each, whose selected subset S sets the
component's first digest through FindAndDelete as before. So each digest is tested against every scalar left, by a
sorted lookup, where the lock with public scalars tests it against one.

  the scalars   N commitments, pushed once after the transaction-only component's checks. Three selections take one
                commitment each: <i> OP_ROLL <bound> OP_MIN OP_ROLL <S> OP_PICK OP_HASH160 OP_EQUALVERIFY, the bound
                the commitments left minus one, so that an index names a commitment and nothing else.
  a table       n entries, each dummy signature J pushed directly before its commitment C, and P selections of
                <i> OP_ROLL <2n+1> OP_MIN OP_DUP OP_PICK <o> OP_ROLL OP_HASH160 OP_EQUALVERIFY OP_ROLL: the index names
                a commitment, the opening is checked against it, and the dummy signature under it goes to
                OP_CHECKMULTISIG. The bound keeps both items on the table or over it: the empty item and the
                copy of the opening that OP_CHECKMULTISIG takes, and the dummy signatures already moved.
  the checks    each component: the four checks of the P2WSH lock with its own opening, a separator between its two
                digests. In a subset component the first two run inside OP_CHECKMULTISIG with the P dummy pairs. A
                subset component has no separator of its own: its first digest begins at the separator before it,
                with its own dummy signatures deleted, so the six digests of a spend stay distinct. The transaction-
                only component's checks take 11 operations, 4 of them stack operations, the fewest that leave its
                opening for its selection; the whole script takes 11 + 18 + 2 x (16 + 10 P) = 201 with 7 and 7.
  the levels    LEVELS: the forger's work 2^98 to 2^130, each with the least expected time to sign on a GPU.
  the figures   the signer's chance a nonce is N p, a subset (N - 1) p, then (N - 2) p. A forger with the openings of
                one spend has one subset per component and three scalars, which it may assign in 3! ways; the three
                pairs of digests are independent, so alpha <= 3! prod (p_D + Delta_D), the bound for independent pairs.
"""
import bisect
import hashlib
import math
import multiprocessing
import os
import secrets
import struct
import time

from . import ecc, predicate as pr, script as _script
from .legacy import _Stack, _delete, _dummy_key, _Pre, _zint, spend_tx
from .script import (OP_0, OP_TRUE, OP_DUP, OP_3DUP, OP_ROT, OP_TUCK, OP_PICK, OP_ROLL, OP_SIZE, OP_EQUALVERIFY,
                     OP_MIN, OP_HASH160, OP_CODESEPARATOR, OP_CHECKSIGVERIFY, OP_CHECKMULTISIGVERIFY, push, num,
                     hash160, count_ops, strip_separators, is_strict_der, MAX_SCRIPT, MAX_OPS, parse, push_value,
                     decode_num, OP_CHECKMULTISIG)

N = ecc.N
# The levels: the forger's work in bits, and the lock that reaches it with the least expected time to sign on a GPU,
# within 10,000 bytes and 201 operations, 7 and 7 openings, every index clamped. The transaction-only component is
# the strictest where a byte is needed, since its nonce search is the cheapest a try.
LEVELS = {
    98: dict(D=(55, 56, 56), n=326, tables=(43, 44)),
    106: dict(D=(55, 56, 55), n=272, tables=(41, 83)),
    114: dict(D=(55, 55, 55), n=210, tables=(75, 91)),
    122: dict(D=(54, 55, 55), n=176, tables=(94, 95)),
    130: dict(D=(54, 55, 54), n=108, tables=(87, 148)),
}
PICKS = (7, 7)


def dummy_signatures(count):
    """Distinct nine-byte signatures (x, y), x a curve x-coordinate below 128, type ALL. Public."""
    xs = [x for x in range(1, 128) if ecc.lift_x(x)]
    out = [bytes([0x30, 0x06, 0x02, 0x01, xs[i % len(xs)], 0x02, 0x01, i // len(xs) + 1, 1]) for i in range(count)]
    assert len(set(out)) == count and all(x[7] < 0x80 for x in out)
    return out


class Lock:
    def __init__(self, D, scalars, openings, picks=PICKS):
        """D: T's exact length in the three components. scalars: s_1 .. s_N. openings: the two tables' secrets u, entry
        j at index j - 1. picks: the openings each subset component selects."""
        self.D, self.picks = tuple(D), tuple(picks)
        self.s = list(scalars)
        self.N = len(self.s)
        self.sigmas = [ecc.der(pr.r, x) for x in self.s]
        self.pool = [hash160(x) for x in self.sigmas]
        self.openings = [list(o) for o in openings]
        self.n = tuple(len(o) for o in self.openings)
        self.coms = [[hash160(x) for x in o] for o in self.openings]
        allJ = dummy_signatures(sum(self.n))
        self.J = [allJ[:self.n[0]], allJ[self.n[0]:]]
        self.build()
        self.check_setup()

    @classmethod
    def generate(cls, D, n, tables, picks=PICKS):
        """Fresh secrets from the operating system. Each scalar in a cell of its own, the cells in a secret order, so
        that the 2N windows around +-s_j are pairwise apart for the loosest D; each has
        over 2^200 values. Each table secret is drawn again while its commitment would read as a strict DER
        signature or repeat one."""
        L = pr.bounds(max(D))[1]
        lo, hi = L + 1, (N - 1) // 2 - L
        width = (hi - lo + 1) // n
        spread = width - 2 * L - 1
        if spread < 1 << 200: raise ValueError('the cells are too narrow for this number of scalars and limit')
        cells = list(range(n)); secrets.SystemRandom().shuffle(cells)
        scalars = [lo + c * width + secrets.randbelow(spread) for c in cells]
        seen, tabs = set(), []
        for size in tables:
            t = []
            while len(t) < size:
                x = os.urandom(32); c = hash160(x)
                if not is_strict_der(c) and c not in seen: t.append(x); seen.add(c)
            tabs.append(t)
        return cls(D, scalars, tabs, picks)

    @classmethod
    def level(cls, bits, D=None):
        """A lock of LEVELS[bits]; other lengths D, for tests, if given."""
        p = LEVELS[bits]
        return cls.generate(D or p['D'], p['n'], p['tables'])

    # ---- the script
    def witness_labels(self):
        """The scriptSig items, bottom first: the second subset component's group, the first's, then the
        transaction-only component's, whose B is on top."""
        out = []
        for c in (2, 1):
            P = self.picks[c - 1]
            out += [('T', c), ('A', c), ('B', c)] + [('pub', c, k) for k in range(P, 0, -1)]
            out += [('open', c, k) for k in range(P, 0, -1)] + [('idx', c, k) for k in range(P, 0, -1)]
            out += [('S', c), ('pidx', c)]
        return out + [('pidx', 0), ('A', 0), ('S', 0), ('T', 0), ('B', 0)]

    def build(self):
        first = ([0, 1, 2], [list(range(1, p + 1)) for p in self.picks])
        self.script, self.seps, _, _ = self._layout(first)
        other = ([self.N - 1, 0, self.N - 2], [list(range(n, n - p, -1)) for n, p in zip(self.n, self.picks)])
        assert self._layout(other)[0] == self.script, 'a depth depends on the choice'

    def _layout(self, chosen, notes=None):
        """The script for the choice `chosen` = (three scalar indices, two lists of table entries in the order of the
        selections); its bytes do not depend on the choice. Returns (script, separators, the index of each scalar
        selection, the index of each table selection). `notes`, a list, collects (offset, text) for listing()."""
        picked, subs = chosen
        st = _Stack(self.witness_labels())
        s = bytearray()
        op = lambda *o: s.extend(bytes(o))
        mark = (lambda t: notes.append((len(s), t))) if notes is not None else (lambda t: None)
        mark('the transaction-only component: its four checks and the size of T')
        # the transaction-only component: z1 is the digest over the whole script, z0 the one after its separator
        # A S T B on top. Four stack operations, the fewest that leave S for its selection (tools/stack_search.py)
        op(OP_3DUP, OP_CHECKSIGVERIFY)                                            # (T, B) at z1
        op(OP_TUCK); s += num(5); op(OP_PICK, OP_CHECKSIGVERIFY)                  # (S, A) at z1
        op(OP_CODESEPARATOR); b0 = len(s)
        op(OP_CHECKSIGVERIFY)                                                     # (S, B) at z0
        op(OP_SIZE); s += num(self.D[0]); op(OP_EQUALVERIFY)                      # T has exactly D bytes
        op(OP_ROT, OP_CHECKSIGVERIFY)                                             # (T, A) at z0; S is left
        for x in (('T', 0), ('A', 0), ('B', 0)): st.s.remove(x)
        assert st.s[-1] == ('S', 0)
        # the scalars' commitments, then one selection for each component
        mark(f'the {self.N} commitments of the scalars, C_1 on top')
        for j in range(self.N - 1, -1, -1): s += push(self.pool[j]); st.push(('P', j))
        pidx = []
        for g in range(3):
            mark(f'component {g}: its scalar, checked against a commitment of those left')
            s += num(st.roll(('pidx', g))); op(OP_ROLL)
            left = sum(1 for x in st.s if x[0] == 'P')
            s += num(left - 1); op(OP_MIN)
            st.pop(1)
            assert all(x[0] == 'P' for x in st.s[len(st.s) - left:]), 'the bound reaches past the commitments'
            pidx.append(st.depth(('P', picked[g])))
            op(OP_ROLL); st.roll(('P', picked[g]))
            if g == 0: s += num(st.roll(('S', 0))); op(OP_ROLL)
            else: s += num(st.pick(('S', g), ('Scopy', g))); op(OP_PICK)
            op(OP_HASH160, OP_EQUALVERIFY); st.pop(2)
        seps, tidx, last = [(0, b0)], [], b0
        for c in (1, 2):
            P, n = self.picks[c - 1], self.n[c - 1]
            # no separator of its own: the first digest begins at the separator before, with this component's dummy
            # signatures deleted, so it differs from every other digest of the transaction
            a = last
            mark(f'subset component {c}: the table of {n} entries, each dummy signature J under its commitment C')
            for j in range(n, 0, -1):
                s += push(self.J[c - 1][j - 1]); st.push(('J', c, j))
                s += push(self.coms[c - 1][j - 1]); st.push(('C', c, j))
            mark(f'subset component {c}: the empty item and a copy of its scalar, for OP_CHECKMULTISIG')
            op(OP_0); st.push(('dummy', c))
            s += num(st.pick(('S', c), ('Sigcopy', c))); op(OP_PICK)
            bound = 2 * n + 1
            idx = []
            for k in range(1, P + 1):
                j = subs[c - 1][k - 1]
                mark(f'subset component {c}: opening {k} of {P}')
                s += num(st.roll(('idx', c, k))); op(OP_ROLL)
                s += num(bound); op(OP_MIN)
                below = st.s[:-1]
                region = below[len(below) - 1 - bound:]
                assert all(x in (('Sigcopy', c), ('dummy', c)) or (x[0] in ('J', 'C') and x[1] == c) for x in region), \
                    'the bound reaches past the table'
                idx.append(st.depth(('C', c, j)))                 # the index on top: OP_PICK reads this depth
                assert idx[-1] <= bound
                op(OP_DUP, OP_PICK); st.push(('Ccopy', c, k))
                s += num(st.roll(('open', c, k))); op(OP_ROLL)
                op(OP_HASH160, OP_EQUALVERIFY); st.pop(2)
                op(OP_ROLL); st.pop(1)
                assert st.depth(('J', c, j)) == idx[-1], 'the dummy signature is not under its commitment'
                st.roll(('J', c, j))
            tidx.append(idx)
            mark(f'subset component {c}: the size of T, then OP_CHECKMULTISIG: (S, A), the {P} dummy pairs and (T, B) at z1')
            s += num(st.pick(('T', c), ('Tcopy', c))); op(OP_PICK, OP_SIZE); s += num(self.D[c]); op(OP_EQUALVERIFY)
            s += num(P + 2); st.push(('m', c))
            s += num(st.pick(('A', c), ('Acopy', c))); op(OP_PICK)
            for k in range(1, P + 1): s += num(st.roll(('pub', c, k))); op(OP_ROLL)
            s += num(st.pick(('B', c), ('Bcopy', c))); op(OP_PICK)
            s += num(P + 2); op(OP_CHECKMULTISIGVERIFY); st.push(('n', c))
            want = ([('n', c), ('Bcopy', c)] + [('pub', c, k) for k in range(P, 0, -1)] + [('Acopy', c), ('m', c), ('Tcopy', c)]
                    + [('J', c, subs[c - 1][k - 1]) for k in range(P, 0, -1)] + [('Sigcopy', c), ('dummy', c)])
            assert st.s[len(st.s) - len(want):][::-1] == want, 'OP_CHECKMULTISIG does not see what it should'
            st.pop(len(want))
            mark(f'subset component {c}: its second digest z0 begins after this separator; (S, B) and (T, A) at z0')
            op(OP_CODESEPARATOR); b = len(s)
            for x in (('T', c), ('A', c), ('S', c), ('B', c)): s += num(st.roll(x)); op(OP_ROLL)
            op(OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY); st.pop(4)                  # (S, B) at z0, then (T, A) at z0
            seps.append((a, b)); last = b
        left = [x for x in st.s if x[0] in ('T', 'A', 'B', 'pub', 'open', 'idx', 'S', 'pidx')]
        assert not left, 'a scriptSig item is left'
        mark('true at the end')
        op(OP_TRUE)
        return bytes(s), seps, pidx, tidx

    def ops(self):
        return count_ops(self.script)

    def listing(self, chosen=None, compact=True):
        """The script as assembly, one item a line, with the sections and the running count of operations."""
        notes = []
        script = self._layout(chosen or ([0, 1, 2], [list(range(1, p + 1)) for p in self.picks]), notes)[0]
        names = {v: k for k, v in vars(_script).items() if k.startswith('OP_') and isinstance(v, int)}
        names[0x51] = 'OP_1'
        at, n, out, notes = 0, 0, [], dict(notes)
        for o, item in parse(script):
            if at in notes: out.append(f'\n# {notes[at]}')
            if o > 0x60: n += 1
            if o in (OP_CHECKMULTISIG, OP_CHECKMULTISIGVERIFY): n += last if last is not None else 20
            last = o - 0x50 if 0x51 <= o <= 0x60 else None
            v = push_value(o, item)
            if v is not None and 0 < len(v) <= 4: text = f'<{decode_num(v)}>'
            elif v is not None and len(v) == 20: text = f'<C {v.hex()[:8]}..>'
            elif v is not None and len(v) == 9: text = f'<J {v.hex()}>'
            elif v is not None: text = f'<{v.hex()}>'
            else: text = names.get(o, f'0x{o:02x}')
            out.append(f'{at:5d}  {text:<28} ops {n}')
            at += len(item)
        if compact:                                          # runs of commitments and dummy signatures, shortened
            short, run = [], []
            for line in out + ['']:
                if ' <C ' in line or ' <J ' in line: run.append(line); continue
                short += run if len(run) <= 4 else run[:2] + [f'       ... {len(run) - 3} more pushes ...'] + run[-1:]
                run = []; short.append(line)
            out = short[:-1]
        return '\n'.join(out)

    def check_setup(self):
        """The rules key generation must meet, checked on every lock."""
        L = pr.bounds(max(self.D))[1]
        if not all(L < x <= (N - 1) // 2 for x in self.s): raise ValueError('a scalar outside L < s <= (q - 1) / 2')
        signed = sorted(v for x in self.s for v in (x, N - x))
        gaps = [b - a for a, b in zip(signed, signed[1:])] + [signed[0] + N - signed[-1]]
        if min(gaps) <= 2 * L: raise ValueError('two acceptance windows overlap')
        coms = self.pool + self.coms[0] + self.coms[1]
        if len(set(coms)) != len(coms): raise ValueError('two commitments are the same')
        if any(is_strict_der(c) for c in self.coms[0] + self.coms[1]):
            raise ValueError('a table commitment reads as a strict DER signature')
        if not all(len(o) == 32 for t in self.openings for o in t): raise ValueError('a table secret is not 32 bytes')
        if len(self.script) > MAX_SCRIPT: raise ValueError(f'{len(self.script):,} bytes, over 10,000')
        if self.ops() > MAX_OPS: raise ValueError(f'{self.ops()} operations, over 201')

    # ---- figures
    def chances(self):
        """The signer's chance of one try: a nonce, a subset of each table."""
        return [k * pr.p_exact(D) for k, D in zip((self.N, self.N - 1, self.N - 2), self.D)]

    def figures(self):
        """dict: the expected tries of each search (a nonce until both tables pass),
        theta of each table, log2 of the total, and log2 of the forger's work."""
        c = self.chances()
        th = [-math.expm1(math.comb(n, P) * math.log1p(-x)) for n, P, x in zip(self.n, self.picks, c[1:])]
        tries = [1 / (c[0] * th[0] * th[1]), 1 / (c[1] * th[1]), 1 / c[2]]
        return dict(tries=tries, theta=th, log2_tries=math.log2(sum(tries)), forgery=-math.log2(self.forgery_bound()))

    def forgery_bound(self):
        """alpha <= 3! prod (p_D + Delta_D): one try with the openings of one spend, any assignment of its scalars."""
        return math.factorial(3) * math.prod(pr.p_upto(D) + pr.delta(D) for D in self.D)

    # ---- the signer
    def table(self, used=()):
        """Sorted keys e s_j mod q of the scalars not in `used`, and (j, e) for each. T = d + e s_j is short where e s_j
        is near -d."""
        rows = sorted(((e * x) % N, j, e) for j, x in enumerate(self.s) if j not in used for e in (1, -1))
        return [k for k, _, _ in rows], [(j, e) for _, j, e in rows]

    def script_sig(self, tx, sol):
        """sol: dict(pool=[j0, j1, j2], subs=[entries of table 1, of table 2]); the scriptSig for tx."""
        sc = self.script
        z = lambda at, dele=(): tx.legacy_digest(0, strip_separators(_delete(sc[at:], dele)))
        _, _, pidx, tidx = self._layout((sol['pool'], sol['subs']))
        v = {}
        for c in (0, 1, 2):
            a, b = self.seps[c]
            sel = [self.J[c - 1][j - 1] for j in sol['subs'][c - 1]] if c else []
            z1, z0 = z(a, sel), z(b)
            sc_j = self.s[sol['pool'][c]]
            e = pr.sign_of(z0, z1, sc_j, self.D[c])
            got = pr.items(z0, z1, sc_j, e) if e else None
            if got is None: raise ValueError(f'component {c}: the opening does not pass')
            v[('T', c)], v[('A', c)], v[('B', c)] = got
            v[('S', c)] = self.sigmas[sol['pool'][c]]
            v[('pidx', c)] = pidx[c]
            for k, j in enumerate(sol['subs'][c - 1] if c else [], 1):
                v[('pub', c, k)] = _dummy_key(self.J[c - 1][j - 1], z1)
                v[('open', c, k)] = self.openings[c - 1][j - 1]
                v[('idx', c, k)] = tidx[c - 1][k - 1]
        items = [v[x] for x in self.witness_labels()]
        return b''.join(num(x) if isinstance(x, int) else push(x) for x in items)


def _lookup(keys, meta, d, a, L):
    """(j, e) of the scalar that gives d a short T of exactly the length between a and L, or None."""
    x = (-d) % N
    i = bisect.bisect_left(keys, x)
    for t in (i - 1, i if i < len(keys) else 0):
        u = (keys[t] - x) % N
        if a <= min(u, N - u) <= L: return meta[t]
    return None


# ---------------------------------------------------------------- the search, on every core
_W = {}


class _Stop(Exception):
    pass


def _init(state):
    _W.update(state)


def _search_nonce(args):
    """The transaction-only component: sequence numbers seq0, seq0 + step, ... at one locktime."""
    seq0, step, count, locktime = args
    hX, hY, D, outs, keys, meta = _W['hX'], _W['hY'], _W['D0'], _W['outs'], _W['keys'], _W['meta']
    a, L = pr.bounds(D)
    rest = outs + struct.pack('<II', locktime, 1)
    sha, pack = hashlib.sha256, struct.Struct('<I').pack
    seq = seq0
    for i in range(count):
        tl = pack(seq) + rest
        x = hX.copy(); x.update(tl); y = hY.copy(); y.update(tl)
        z1 = int.from_bytes(sha(x.digest()).digest(), 'big'); z0 = int.from_bytes(sha(y.digest()).digest(), 'big')
        hit = _lookup(keys, meta, 2 * (z0 - z1) % N, a, L)
        if hit: return seq, hit, i + 1
        seq += step
    return None, None, count


def _search_subset(args):
    """A subset component: all subsets whose first selected dummy signature, in script order, is at position c0."""
    comp, c0 = args[:2]
    limit = args[2] if len(args) > 2 else None
    q = _W['sub'][comp]
    base, pos, z0, D, tl, h0, picks, keys, meta = (q[k] for k in ('base', 'pos', 'z0', 'D', 'tail', 'h0', 'picks', 'keys', 'meta'))
    a, L = pr.bounds(D)
    n = len(pos); sha = hashlib.sha256; tries = 0; found = None

    def test(h):
        nonlocal tries
        tries += 1
        if limit and tries > limit: raise _Stop
        z1 = int.from_bytes(sha(h.digest()).digest(), 'big')
        return _lookup(keys, meta, 2 * (z0 - z1) % N, a, L)

    def rec(depth, start, h, cursor, chosen):
        nonlocal found
        if depth == picks - 1:
            for c in range(start, n):
                p = pos[c][0]; h.update(base[cursor:p]); cursor = p
                x = h.copy(); x.update(base[p + 10:]); x.update(tl)
                hit = test(x)
                if hit: found = (chosen + [pos[c][1]], hit); return True
            return False
        for c in range(start, n - (picks - 1 - depth)):
            p = pos[c][0]; h2 = h.copy(); h2.update(base[cursor:p])
            if rec(depth + 1, c + 1, h2, p + 10, chosen + [pos[c][1]]): return True
        return False

    p = pos[c0][0]; h = h0.copy(); h.update(base[:p])
    try: rec(1, c0 + 1, h, p + 10, [pos[c0][1]])
    except _Stop: tries -= 1
    return found, tries


def _subset_state(lock, comp, pre, tl, used):
    a, b = lock.seps[comp + 1]
    base = strip_separators(lock.script[a:])
    J = lock.J[comp]
    pos = sorted((base.find(push(J[j - 1])), j) for j in range(1, lock.n[comp] + 1))
    assert all(p >= 0 and base.count(push(J[j - 1])) == 1 for p, j in pos)
    codeY = strip_separators(lock.script[b:]); hz = pre.state(len(codeY)); hz.update(codeY); hz.update(tl)
    keys, meta = lock.table(used)
    return dict(base=bytes(base), pos=pos, z0=_zint(hz), D=lock.D[comp + 1], tail=tl,
                h0=pre.state(len(base) - 10 * lock.picks[comp]), picks=lock.picks[comp], keys=keys, meta=meta)


def search(lock, outpoint, outputs, workers=None, log=print, locktime=500_000_000):
    """A nonce, two subsets and three scalars, on every core. Returns (sequence, locktime, sol, figures)."""
    workers = workers or os.cpu_count() or 1
    pre = _Pre(outpoint, outputs)
    codeX = strip_separators(lock.script); codeY = strip_separators(lock.script[lock.seps[0][1]:])
    hX = pre.state(len(codeX)); hX.update(codeX); hY = pre.state(len(codeY)); hY.update(codeY)
    keys, meta = lock.table()
    ctx = multiprocessing.get_context('fork')
    fig = dict(nonce_tries=0, subset_tries=[0, 0], nonces=0, seconds=0.0)
    t0 = time.time(); seq0 = 0
    while True:
        with ctx.Pool(workers, _init, ({'hX': hX, 'hY': hY, 'D0': lock.D[0], 'outs': pre.outs, 'keys': keys, 'meta': meta},)) as pool:
            chunk = 1 << 14; best = None
            while best is None:
                for sq, hit, tries in pool.map(_search_nonce, [(seq0 + w, workers, chunk, locktime) for w in range(workers)]):
                    fig['nonce_tries'] += tries
                    if sq is not None and (best is None or sq < best[0]): best = (sq, hit)
                seq0 += workers * chunk
                if seq0 >= 0xfffffff0: seq0, locktime = 0, locktime + 1
        seq, (j0, _) = best
        fig['nonces'] += 1
        tl = pre.tail(seq, locktime)
        used, subs = [j0], []
        for comp in (0, 1):
            q = _subset_state(lock, comp, pre, tl, used)
            found = None
            with ctx.Pool(workers, _init, ({'sub': {comp: q}},)) as pool:
                for got, tries in pool.imap_unordered(_search_subset, [(comp, c0) for c0 in range(lock.n[comp] - lock.picks[comp] + 1)]):
                    fig['subset_tries'][comp] += tries
                    if got and found is None:
                        found = got; pool.terminate(); break
            if found is None: break
            subs.append(sorted(found[0])); used.append(found[1][0])
        if len(subs) == 2: break
        if log: log('  no subset for this nonce: the next one')
        seq0 = seq + 1
    fig['seconds'] = time.time() - t0
    return seq, locktime, dict(pool=used, subs=subs), fig


def to_json(lock, network):
    return dict(lock='legacy-scalars', network=network, D=list(lock.D), picks=list(lock.picks),
                scalars=['%064x' % x for x in lock.s], openings=[[x.hex() for x in t] for t in lock.openings],
                script=lock.script.hex(), spent_by=None)


def from_json(d):
    if d.get('lock') != 'legacy-scalars': raise ValueError('not a legacy lock with committed scalars')
    lock = Lock(d['D'], [int(x, 16) for x in d['scalars']], [[bytes.fromhex(x) for x in t] for t in d['openings']], d['picks'])
    if lock.script.hex() != d['script']: raise ValueError('the secrets do not give the script of this file')
    return lock
