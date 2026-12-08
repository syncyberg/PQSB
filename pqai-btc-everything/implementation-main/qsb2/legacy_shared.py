"""The legacy lock with committed scalars and one table shared by both subset components.

The lock of legacy_scalars.py gives each subset component a table of its own. Here both draw from one table of n
entries, so each component chooses from about C(n, 7) subsets instead of C(n / 2, 7) for the same bytes.

  the table      n entries, each dummy signature J pushed directly before its commitment C = HASH160(x), x a secret
                 of 32 bytes. Since HASH160(x) = RIPEMD160(SHA256(x)), one commitment opens in two ways.
  component 1    opens its entries with x and OP_HASH160.
  component 2    opens its entries with SHA256(x) and OP_RIPEMD160.
  the digests    both components run OP_CHECKMULTISIG after the table and before any separator of their own, so
                 the first digest of each begins at the transaction-only component's separator and holds the whole
                 table, with that component's own dummy signatures deleted. A separator after the two
                 OP_CHECKMULTISIGs starts component 1's second digest, and one more starts component 2's.

Why the forger cannot move openings between the components. A spend shows x for component 1's entries and SHA256(x)
for component 2's. Component 1 needs x, which the forger has for component 1's own entries alone. Component 2 needs
SHA256(x), which the forger also has for component 1's entries, but those were taken out of the table by component
1: a second selection of one entry hands OP_CHECKMULTISIG a commitment, which is no strict DER signature. So each
component has one subset, as with two tables, and the forger's bound is the same: alpha <= 3! prod (p_D + Delta_D).
That is an argument, checked by tests, not a proof.

Not a level of the README yet: a candidate for the levels, built to be measured.
"""
import hashlib
import math
import multiprocessing
import os
import secrets
import time

from . import ecc, legacy_scalars as ls, predicate as pr
from .legacy import _Stack, _delete, _dummy_key, _Pre, spend_tx  # noqa: F401  (spend_tx: for callers)
from .script import (OP_0, OP_TRUE, OP_3DUP, OP_ROT, OP_TUCK, OP_DUP, OP_PICK, OP_ROLL, OP_SIZE, OP_EQUALVERIFY, OP_MIN,
                     OP_HASH160, OP_RIPEMD160, OP_CODESEPARATOR, OP_CHECKSIGVERIFY, OP_CHECKMULTISIGVERIFY, push, num,
                     hash160, count_ops, strip_separators, is_strict_der, MAX_SCRIPT, MAX_OPS)

N = ecc.N
PICKS = (7, 7)


class Lock(ls.Lock):
    def __init__(self, D, scalars, openings, picks=PICKS):
        """openings: the secrets x of the one table, entry j at index j - 1."""
        self.D, self.picks = tuple(D), tuple(picks)
        self.s = list(scalars)
        self.N = len(self.s)
        self.sigmas = [ecc.der(pr.r, x) for x in self.s]
        self.pool = [hash160(x) for x in self.sigmas]
        self.secrets = list(openings)
        self.size = len(self.secrets)
        self.coms_one = [hash160(x) for x in self.secrets]
        self.J_one = ls.dummy_signatures(self.size)
        # what each component opens an entry with
        self.opens = [list(self.secrets), [hashlib.sha256(x).digest() for x in self.secrets]]
        self.n = (self.size, self.size - self.picks[0])      # the entries each component can choose among
        self.build()
        self.check_setup()

    @classmethod
    def generate(cls, D, n, size, picks=PICKS):
        """Fresh secrets: n scalars as in legacy_scalars, and one table of `size` secrets of 32 bytes, each drawn again
        while its commitment would read as a strict DER signature or repeat one."""
        L = pr.bounds(max(D))[1]
        lo, hi = L + 1, (N - 1) // 2 - L
        width = (hi - lo + 1) // n
        if width - 2 * L - 1 < 1 << 200: raise ValueError('the cells are too narrow for this number of scalars and limit')
        cells = list(range(n)); secrets.SystemRandom().shuffle(cells)
        scalars = [lo + c * width + secrets.randbelow(width - 2 * L - 1) for c in cells]
        seen, tab = set(), []
        while len(tab) < size:
            x = os.urandom(32); c = hash160(x)
            if not is_strict_der(c) and c not in seen: tab.append(x); seen.add(c)
        return cls(D, scalars, tab, picks)

    # ---- the script
    def build(self):
        P1, P2 = self.picks
        first = ([0, 1, 2], [list(range(1, P1 + 1)), list(range(P1 + 1, P1 + P2 + 1))])
        self.script, self.seps, _, _ = self._layout(first)
        other = ([self.N - 1, 0, self.N - 2], [list(range(self.size, self.size - P1, -1)),
                                               list(range(self.size - P1, self.size - P1 - P2, -1))])
        assert self._layout(other)[0] == self.script, 'a depth depends on the choice'

    def _layout(self, chosen, notes=None, depths=None):
        """As legacy_scalars.Lock._layout, for one shared table; subs hold entries of that table, 1 .. size. `depths`, a
        dict, receives for each subset component the index that would name each entry's commitment at its first
        selection, for tests."""
        picked, subs = chosen
        assert not set(subs[0]) & set(subs[1]), 'the two subsets share an entry'
        st = _Stack(self.witness_labels())
        s = bytearray()
        op = lambda *o: s.extend(bytes(o))
        mark = (lambda t: notes.append((len(s), t))) if notes is not None else (lambda t: None)
        mark('the transaction-only component: its four checks and the size of T')
        op(OP_3DUP, OP_CHECKSIGVERIFY)                                            # (T, B) at z1
        op(OP_TUCK); s += num(5); op(OP_PICK, OP_CHECKSIGVERIFY)                  # (S, A) at z1
        op(OP_CODESEPARATOR); b0 = len(s)
        op(OP_CHECKSIGVERIFY)                                                     # (S, B) at z0
        op(OP_SIZE); s += num(self.D[0]); op(OP_EQUALVERIFY)
        op(OP_ROT, OP_CHECKSIGVERIFY)                                             # (T, A) at z0; S is left
        for x in (('T', 0), ('A', 0), ('B', 0)): st.s.remove(x)
        assert st.s[-1] == ('S', 0)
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
        mark(f'the shared table of {self.size} entries, each dummy signature J under its commitment C')
        for j in range(self.size, 0, -1):
            s += push(self.J_one[j - 1]); st.push(('J', j))
            s += push(self.coms_one[j - 1]); st.push(('C', j))
        tidx = []
        for c in (1, 2):
            P = self.picks[c - 1]
            mark(f'subset component {c}: the empty item and a copy of its scalar, for OP_CHECKMULTISIG')
            op(OP_0); st.push(('dummy', c))
            s += num(st.pick(('S', c), ('Sigcopy', c))); op(OP_PICK)
            table_items = sum(1 for x in st.s if x[0] in ('J', 'C'))
            bound = table_items + 1                       # the table and the two items over it
            idx = []
            for k in range(1, P + 1):
                j = subs[c - 1][k - 1]
                mark(f'subset component {c}: opening {k} of {P}')
                s += num(st.roll(('idx', c, k))); op(OP_ROLL)
                s += num(bound); op(OP_MIN)
                below = st.s[:-1]
                if k == 1 and depths is not None:
                    depths[c] = {x[1]: st.depth(x) for x in st.s if x[0] == 'C'}
                region = below[len(below) - 1 - bound:]
                assert all(x in (('Sigcopy', c), ('dummy', c)) or x[0] in ('J', 'C') or (x[0] == 'Jsel' and x[1] == c)
                           for x in region), 'the bound reaches past the table'
                idx.append(st.depth(('C', j)))
                assert idx[-1] <= bound
                op(OP_DUP, OP_PICK); st.push(('Ccopy', c, k))
                s += num(st.roll(('open', c, k))); op(OP_ROLL)
                op(OP_HASH160 if c == 1 else OP_RIPEMD160, OP_EQUALVERIFY); st.pop(2)
                op(OP_ROLL); st.pop(1)
                assert st.depth(('J', j)) == idx[-1], 'the dummy signature is not under its commitment'
                st.roll(('J', j)); st.s[-1] = ('Jsel', c, j)
            tidx.append(idx)
            mark(f'subset component {c}: the size of T, then OP_CHECKMULTISIG: (S, A), the {P} dummy pairs and (T, B) at z1')
            s += num(st.pick(('T', c), ('Tcopy', c))); op(OP_PICK, OP_SIZE); s += num(self.D[c]); op(OP_EQUALVERIFY)
            s += num(P + 2); st.push(('m', c))
            s += num(st.pick(('A', c), ('Acopy', c))); op(OP_PICK)
            for k in range(1, P + 1): s += num(st.roll(('pub', c, k))); op(OP_ROLL)
            s += num(st.pick(('B', c), ('Bcopy', c))); op(OP_PICK)
            s += num(P + 2); op(OP_CHECKMULTISIGVERIFY); st.push(('n', c))
            want = ([('n', c), ('Bcopy', c)] + [('pub', c, k) for k in range(P, 0, -1)] + [('Acopy', c), ('m', c), ('Tcopy', c)]
                    + [('Jsel', c, subs[c - 1][k - 1]) for k in range(P, 0, -1)] + [('Sigcopy', c), ('dummy', c)])
            assert st.s[len(st.s) - len(want):][::-1] == want, 'OP_CHECKMULTISIG does not see what it should'
            st.pop(len(want))
        seps = [(0, b0)]
        for c in (1, 2):
            mark(f'subset component {c}: its second digest z0 begins after this separator; (S, B) and (T, A) at z0')
            op(OP_CODESEPARATOR); b = len(s)
            for x in (('T', c), ('A', c), ('S', c), ('B', c)): s += num(st.roll(x)); op(OP_ROLL)
            op(OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY); st.pop(4)
            seps.append((b0, b))
        left = [x for x in st.s if x[0] in ('T', 'A', 'B', 'pub', 'open', 'idx', 'S', 'pidx')]
        assert not left, 'a scriptSig item is left'
        mark('true at the end')
        op(OP_TRUE)
        return bytes(s), seps, pidx, tidx

    def check_setup(self):
        L = pr.bounds(max(self.D))[1]
        if not all(L < x <= (N - 1) // 2 for x in self.s): raise ValueError('a scalar outside L < s <= (q - 1) / 2')
        signed = sorted(v for x in self.s for v in (x, N - x))
        gaps = [b - a for a, b in zip(signed, signed[1:])] + [signed[0] + N - signed[-1]]
        if min(gaps) <= 2 * L: raise ValueError('two acceptance windows overlap')
        coms = self.pool + self.coms_one
        if len(set(coms)) != len(coms): raise ValueError('two commitments are the same')
        if any(is_strict_der(c) for c in self.coms_one + self.pool):
            raise ValueError('a commitment reads as a strict DER signature')
        if not all(len(o) == 32 for o in self.secrets): raise ValueError('a table secret is not 32 bytes')
        if len(self.script) > MAX_SCRIPT: raise ValueError(f'{len(self.script):,} bytes, over 10,000')
        if count_ops(self.script) > MAX_OPS: raise ValueError(f'{count_ops(self.script)} operations, over 201')

    # ---- figures: as legacy_scalars, with n = (size, size - P1)
    # (figures() and forgery_bound() of the parent read self.n and self.picks)

    def script_sig(self, tx, sol):
        sc = self.script
        z = lambda at, dele=(): tx.legacy_digest(0, strip_separators(_delete(sc[at:], dele)))
        _, _, pidx, tidx = self._layout((sol['pool'], sol['subs']))
        v = {}
        for c in (0, 1, 2):
            a, b = self.seps[c]
            sel = [self.J_one[j - 1] for j in sol['subs'][c - 1]] if c else []
            z1, z0 = z(a, sel), z(b)
            sc_j = self.s[sol['pool'][c]]
            e = pr.sign_of(z0, z1, sc_j, self.D[c])
            got = pr.items(z0, z1, sc_j, e) if e else None
            if got is None: raise ValueError(f'component {c}: the opening does not pass')
            v[('T', c)], v[('A', c)], v[('B', c)] = got
            v[('S', c)] = self.sigmas[sol['pool'][c]]
            v[('pidx', c)] = pidx[c]
            for k, j in enumerate(sol['subs'][c - 1] if c else [], 1):
                v[('pub', c, k)] = _dummy_key(self.J_one[j - 1], z1)
                v[('open', c, k)] = self.opens[c - 1][j - 1]
                v[('idx', c, k)] = tidx[c - 1][k - 1]
        items = [v[x] for x in self.witness_labels()]
        return b''.join(num(x) if isinstance(x, int) else push(x) for x in items)


def _subset_state(lock, comp, pre, tl, used, taken):
    """The search state of subset component comp (0 or 1): every entry of the table not in `taken`."""
    a, b = lock.seps[comp + 1]
    base = strip_separators(lock.script[a:])
    pos = sorted((base.find(push(lock.J_one[j - 1])), j) for j in range(1, lock.size + 1) if j not in taken)
    assert all(p >= 0 and base.count(push(lock.J_one[j - 1])) == 1 for p, j in pos)
    codeY = strip_separators(lock.script[b:]); hz = pre.state(len(codeY)); hz.update(codeY); hz.update(tl)
    keys, meta = lock.table(used)
    return dict(base=bytes(base), pos=pos, z0=ls._zint(hz), D=lock.D[comp + 1], tail=tl,
                h0=pre.state(len(base) - 10 * lock.picks[comp]), picks=lock.picks[comp], keys=keys, meta=meta)


def search(lock, outpoint, outputs, workers=None, log=print, locktime=500_000_000):
    """As legacy_scalars.search; the second subset component chooses among the entries the first left."""
    workers = workers or os.cpu_count() or 1
    pre = _Pre(outpoint, outputs)
    codeX = strip_separators(lock.script); codeY = strip_separators(lock.script[lock.seps[0][1]:])
    hX = pre.state(len(codeX)); hX.update(codeX); hY = pre.state(len(codeY)); hY.update(codeY)
    keys, meta = lock.table()
    ctx = multiprocessing.get_context('fork')
    fig = dict(nonce_tries=0, subset_tries=[0, 0], nonces=0, seconds=0.0)
    t0 = time.time(); seq0 = 0
    while True:
        with ctx.Pool(workers, ls._init, ({'hX': hX, 'hY': hY, 'D0': lock.D[0], 'outs': pre.outs, 'keys': keys, 'meta': meta},)) as pool:
            chunk = 1 << 14; best = None
            while best is None:
                for sq, hit, tries in pool.map(ls._search_nonce, [(seq0 + w, workers, chunk, locktime) for w in range(workers)]):
                    fig['nonce_tries'] += tries
                    if sq is not None and (best is None or sq < best[0]): best = (sq, hit)
                seq0 += workers * chunk
                if seq0 >= 0xfffffff0: seq0, locktime = 0, locktime + 1
        seq, (j0, _) = best
        fig['nonces'] += 1
        tl = pre.tail(seq, locktime)
        used, subs, taken = [j0], [], set()
        for comp in (0, 1):
            q = _subset_state(lock, comp, pre, tl, used, taken)
            found = None
            with ctx.Pool(workers, ls._init, ({'sub': {comp: q}},)) as pool:
                for got, tries in pool.imap_unordered(ls._search_subset, [(comp, c0) for c0 in range(len(q['pos']) - lock.picks[comp] + 1)]):
                    fig['subset_tries'][comp] += tries
                    if got and found is None:
                        found = got; pool.terminate(); break
            if found is None: break
            subs.append(sorted(found[0])); used.append(found[1][0]); taken |= set(found[0])
        if len(subs) == 2: break
        if log: log('  no subset for this nonce: the next one')
        seq0 = seq + 1
    fig['seconds'] = time.time() - t0
    return seq, locktime, dict(pool=used, subs=subs), fig


# The candidate settings measured against legacy_scalars.LEVELS, one shared table each: (D, scalars, table entries).
CANDIDATES = {
    98: ((55, 56, 56), 382, 49),
    106: ((55, 55, 56), 340, 78),
    114: ((55, 55, 55), 316, 94),
    122: ((54, 55, 55), 312, 97),
    130: ((54, 54, 55), 232, 151),
    138: ((54, 54, 54), 176, 189),
}


def candidate(bits, D=None):
    """The lock of CANDIDATES[bits]; other lengths D, for tests, if given."""
    d, n, size = CANDIDATES[bits]
    return Lock.generate(D or d, n, size)


def to_json(lock, network):
    return dict(lock='legacy-shared', network=network, D=list(lock.D), picks=list(lock.picks),
                scalars=['%064x' % x for x in lock.s], openings=[x.hex() for x in lock.secrets],
                script=lock.script.hex(), spent_by=None)


def from_json(d):
    if d.get('lock') != 'legacy-shared': raise ValueError('not a legacy lock with one shared table')
    lock = Lock(d['D'], [int(x, 16) for x in d['scalars']], [bytes.fromhex(x) for x in d['openings']], d['picks'])
    if lock.script.hex() != d['script']: raise ValueError('the secrets do not give the script of this file')
    return lock
