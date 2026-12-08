"""Shortest stack-operation sequences for the parts of the legacy lock with committed scalars, by exhaustive search.

Each part is a small abstract machine: the items it needs, the checks it must make, and every stack opcode Bitcoin
Script has (DUP, DROP, NIP, OVER, SWAP, ROT, TUCK, 2DUP, 3DUP, 2OVER, 2SWAP, 2ROT, 2DROP, PICK n, ROLL n, and the alt
stack). Breadth-first by the number of stack operations, so the first solution found is a shortest one, within the
model. The checks themselves (CHECKSIGVERIFY, SIZE and EQUALVERIFY, HASH160, CODESEPARATOR, OP_CHECKMULTISIGVERIFY)
have a fixed count and are applied as soon as the stack allows; a number pushed for a depth or a count is free, as
in Bitcoin's count.

  gate      a component's four checks (S, A) and (T, B) at z1, (S, B) and (T, A) at z0, and the size of T; T, A, S, B
            from the scriptSig in any order on top; optionally S kept for the scalar check after it
  round     the end of a subset component: copies of S, T, A, B in OP_CHECKMULTISIG's frame
            [0, S, J.., T, m, A, keys.., B, n] (or the same pairs in another order), and (S, B), (T, A) at z0. The four
            items start deep, under the table, reached only by PICK or ROLL; the openings (J..) and the dummy keys
            are blocks the rest of the component puts on the stack
  opening   one opening of a table: fetch the index and the opening from deep, clamp the index (OP_MIN) before any
            use, copy or move the commitment it names, check HASH160 of the opening against it, and move the dummy
            signature next to it out of the table. The index is one value; both uses must land on the pair
  scalar    one scalar selection: fetch the index from under the commitments, clamp it, move the commitment it names
            out, and check HASH160 of the scalar's opening against it

These are bounded searches over models of the parts, not proofs about every possible script.
"""
import argparse
import itertools
import json
import time

ST = ('DUP', 'DROP', 'NIP', 'OVER', 'SWAP', 'ROT', 'TUCK', '2DUP', '3DUP', '2OVER', '2SWAP', '2ROT', '2DROP')


def stack_moves(s, alt, floor=0, deep=True, frozen=('|',)):
    """(new stack, new alt stack, name) for every stack operation on s, a tuple bottom first. Items below `floor`
    are reached only by PICK and ROLL (deep=True); the operations that work on the top need their items above it."""
    n = len(s)
    top = n - floor                                     # items an ordinary operation may touch
    if top >= 1:
        yield s + s[-1:], alt, 'DUP'
        yield s[:-1], alt, 'DROP'
        yield s[:-1], alt + s[-1:], 'TOALTSTACK'
    if alt: yield s + alt[-1:], alt[:-1], 'FROMALTSTACK'
    if top >= 2:
        yield s[:-2] + s[-1:], alt, 'NIP'
        yield s + s[-2:-1], alt, 'OVER'
        yield s[:-2] + s[-1:] + s[-2:-1], alt, 'SWAP'
        yield s[:-2] + s[-1:] + s[-2:], alt, 'TUCK'
        yield s + s[-2:], alt, '2DUP'
        yield s[:-2], alt, '2DROP'
    if top >= 3:
        yield s[:-3] + s[-2:] + s[-3:-2], alt, 'ROT'
        yield s + s[-3:], alt, '3DUP'
    if top >= 4:
        yield s + s[-4:-2], alt, '2OVER'
        yield s[:-4] + s[-2:] + s[-4:-2], alt, '2SWAP'
    if top >= 6: yield s[:-6] + s[-4:] + s[-6:-4], alt, '2ROT'
    for d in range(2, n):                               # 0 PICK, 1 PICK, 1 ROLL are DUP, OVER, SWAP
        x = s[n - 1 - d]
        if x in frozen: continue                        # the rest of the stack, or a block, never moved
        yield s + (x,), alt, f'{d} PICK'
        if d >= 3 or n - 1 - d < floor: yield s[:n - 1 - d] + s[n - d:] + (x,), alt, f'{d} ROLL'


def bfs(starts, step_fixed, goal, max_moves, seconds, moves=stack_moves):
    """starts: [(state, path)]. step_fixed(state, path): every state reachable by fixed-count actions, with paths.
    goal(state): done. Returns (moves, path, final state, states seen, complete)."""
    t0 = time.time(); seen = set(); frontier = {}
    for st, p in starts:
        for st2, p2 in step_fixed(st, p):
            if st2 not in seen: seen.add(st2); frontier[st2] = p2
    for depth in range(max_moves + 1):
        for st, p in frontier.items():
            if goal(st): return depth, p, st, len(seen), True
        if depth == max_moves: break
        nxt = {}
        for i, (st, p) in enumerate(frontier.items()):
            if i % 2000 == 0 and time.time() - t0 > seconds: return None, None, None, len(seen), False
            for st1, op in moves(st):
                for st2, p2 in step_fixed(st1, p + (op,)):
                    if st2 not in seen: seen.add(st2); nxt[st2] = p2
        frontier = nxt
    return None, None, None, len(seen), True


# ---------------------------------------------------------------- a component's four checks
PAIRS1, PAIRS0 = {('S', 'A'): 1, ('T', 'B'): 2}, {('S', 'B'): 4, ('T', 'A'): 8}


def gate(keep_s, max_moves=5, seconds=120):
    """State: (stack, alt, checks done as bits, T sized, separator done)."""
    def fixed(state, path):
        s, alt, mask, sized, sep = state
        if s and s[-1] == 'T' and not sized: sized = True; path = path + ('SIZE <D> EQUALVERIFY',)
        yield (s, alt, mask, sized, sep), path
        if not sep and mask & 3 == 3: yield from fixed((s, alt, mask, sized, True), path + ('CODESEPARATOR',))
        pairs = PAIRS0 if sep else PAIRS1
        bit = pairs.get(tuple(s[-2:]), 0)
        if bit and not mask & bit: yield from fixed((s[:-2], alt, mask | bit, sized, sep), path + (f'CHECKSIGVERIFY {s[-2]},{s[-1]}',))

    def moves(state):
        s, alt, mask, sized, sep = state
        if len(s) > 8: return
        for s1, a1, op in stack_moves(s, alt): yield (s1, a1, mask, sized, sep), op

    def goal(state):
        s, alt, mask, sized, sep = state
        return mask == 15 and sized and (not keep_s or 'S' in s or 'S' in alt)

    starts = [((p, (), 0, False, False), (f'start {" ".join(p)}',)) for p in itertools.permutations('TASB')]
    return bfs(starts, fixed, goal, max_moves, seconds, moves)


# ---------------------------------------------------------------- the end of a subset component
FRAMES = [order for order in itertools.permutations(('S', 'J', 'T'))]
KEY = {'S': 'A', 'J': 'P', 'T': 'B'}


def round_end(max_moves=8, seconds=1800):
    """Items above '|' are near the top; S, T, A, B start under it, in any order, reached only by PICK or ROLL. '0',
    'm', 'n' are pushed when needed (free); 'J' and 'P' come from the rest of the component, once each. Iterative
    deepening with a lower bound: each of S, T, A, B still needed and not above '|' costs at least one operation.
    State: (stack, alt, frame done, z0 bits, sized, separator done, J done, P done)."""
    def frame_ok(top):
        if len(top) != 9 or top[0] != '0' or top[4] != 'm' or top[8] != 'n': return False
        sigs, keys = top[1:4], top[5:8]
        return sigs in FRAMES and tuple(KEY[x] for x in sigs) == keys

    def closure(state, path, depth=0):
        s, alt, cms, z0, sized, sep, j, p = state
        if s and s[-1] == 'T' and not sized: sized = True; path = path + ('SIZE <D> EQUALVERIFY',)
        yield (s, alt, cms, z0, sized, sep, j, p), path
        if depth > 6: return
        if not cms and len(s) >= 9 and frame_ok(s[-9:]):
            yield from closure((s[:-9], alt, True, z0, sized, sep, j, p), path + ('CHECKMULTISIGVERIFY',), depth + 1)
        if not sep: yield from closure((s, alt, cms, z0, sized, True, j, p), path + ('CODESEPARATOR',), depth + 1)
        bit = PAIRS0.get(tuple(s[-2:]), 0)
        if sep and bit and not z0 & bit:
            yield from closure((s[:-2], alt, cms, z0 | bit, sized, sep, j, p), path + (f'CHECKSIGVERIFY {s[-2]},{s[-1]}',), depth + 1)
        if not cms:                                       # free, each in its place in the frame (never moved after)
            up = s[s.index('|') + 1:]
            top = up[-1] if up else None
            sigs = sum(1 for x in up if x in ('S', 'T', 'J'))
            if '0' not in up:
                yield from closure((s + ('0',), alt, cms, z0, sized, sep, j, p), path + ('push 0',), depth + 1)
            elif not j and (top in ('0', 'S', 'T')):
                yield from closure((s + ('J',), alt, cms, z0, sized, sep, True, p), path + ('the openings J..',), depth + 1)
            elif 'm' not in up and top in ('S', 'T', 'J') and j:
                yield from closure((s + ('m',), alt, cms, z0, sized, sep, j, p), path + ('push m',), depth + 1)
            elif 'm' in up and not p and top in ('m', 'A', 'B'):
                yield from closure((s + ('P',), alt, cms, z0, sized, sep, j, True), path + ('the dummy keys P..',), depth + 1)
            elif 'm' in up and p and 'n' not in up and top in ('A', 'B', 'P'):
                yield from closure((s + ('n',), alt, cms, z0, sized, sep, j, p), path + ('push n',), depth + 1)

    def need(state):
        s, alt, cms, z0, sized, sep, j, p = state
        up = set(s[s.index('|') + 1:]) | set(alt)
        want = set() if cms else {'S', 'T', 'A', 'B'}
        if not z0 & 4: want |= {'S', 'B'}
        if not z0 & 8: want |= {'T', 'A'}
        return len(want - up)

    def goal(state):
        return state[2] and state[3] == 12 and state[4]

    t0 = time.time(); stats = {'nodes': 0}

    def dfs(state, path, budget, table):
        stats['nodes'] += 1
        if goal(state): return path
        if need(state) > budget: return None
        key = state
        if table.get(key, -1) >= budget: return None
        table[key] = budget
        if budget == 0 or time.time() - t0 > seconds: return None
        s, alt, cms, z0, sized, sep, j, p = state
        if len(s) - s.index('|') > 12: return None
        frozen = ('|', '0', 'J', 'm', 'P', 'n')
        floor = max(i for i, x in enumerate(s) if x in frozen) + 1
        for s1, a1, op in stack_moves(s, alt, floor, frozen=frozen):
            for st2, p2 in closure((s1, a1, cms, z0, sized, sep, j, p), path + (op,)):
                got = dfs(st2, p2, budget - 1, table)
                if got: return got
        return None

    starts = [((perm + ('|',), (), False, 0, False, False, False, False), (f'deep: {" ".join(perm)}',))
              for perm in itertools.permutations('TASB')]
    for budget in range(max_moves + 1):
        table = {}
        for st, p in starts:
            for st2, p2 in closure(st, p):
                got = dfs(st2, p2, budget, table)
                if got: return budget, got, None, stats['nodes'], True
        if time.time() - t0 > seconds: return None, None, None, stats['nodes'], False
        print(f'  round end: no solution with {budget} stack operations ({stats["nodes"]:,} nodes, {time.time() - t0:.0f} s)', flush=True)
    return None, None, None, stats['nodes'], True


# ---------------------------------------------------------------- one opening of a table
def opening(clamp=True, max_ops=9, seconds=600):
    """Tokens: 'i' the index as fetched, 'k' the index clamped, 'o' the opening, 'h' its hash, 'C' a copy or the
    original of the commitment, 'J' the dummy signature moved out. The table pair sits under '|' with the commitment
    `c_over` (True: C over J). A dynamic PICK or ROLL takes the index on top; the witness gives one value v, so each
    dynamic use lands at depth v of the stack it sees. The first use fixes which item v names; a second use must land
    on the other item of the pair. Counted: every opcode."""
    # state: (stack above the table as a tuple, alt, fetched i, fetched o, matched, J out, first use: None or
    # (above, which item, removed)) where `above` = items over the table at that use
    def moves(state):
        s, alt, fi, fo, matched, jout, first, cover = state
        if len(s) > 7: return
        if not fi: yield (s + ('i',), alt, True, fo, matched, jout, first, cover), '<d> ROLL (the index)'
        if not fo: yield (s + ('o',), alt, fi, True, matched, jout, first, cover), '<d> ROLL (the opening)'
        if s and s[-1] == 'i': yield (s[:-1] + ('k',), alt, fi, fo, matched, jout, first, cover), '<2n+1> MIN'
        if s and s[-1] == 'o': yield (s[:-1] + ('h',), alt, fi, fo, matched, jout, first, cover), 'HASH160'
        if len(s) >= 2 and set(s[-2:]) == {'h', 'C'} and not matched:
            yield (s[:-2], alt, fi, fo, True, jout, first, cover), 'EQUALVERIFY'
        dyn = ('k',) if clamp else ('k', 'i')
        if s and s[-1] in dyn:
            above = len(s) - 1                          # items over the table once the index is popped
            for kind in ('PICK', 'ROLL'):
                if first is None:
                    for item in ('C', 'J'):
                        if item == 'J' and kind == 'PICK': continue      # the dummy must leave the table
                        yield (s[:-1] + (item,), alt, fi, fo, matched, jout or item == 'J',
                               (above, item, kind == 'ROLL'), cover), f'{kind} (the index: {item})'
                else:
                    a1, item1, removed = first
                    other = 'J' if item1 == 'C' else 'C'
                    if other == 'J' and kind == 'PICK': continue
                    # depth of `other` now: the pair offset (C over J: C at 0, J at 1) plus the items over the table
                    off1 = 0 if (item1 == 'C') == cover else 1
                    off2 = 1 - off1
                    if removed and off1 < off2: off2 -= 1       # the first item left from above the second
                    if a1 + off1 == above + off2:               # the same value v lands on it
                        yield (s[:-1] + (other,), alt, fi, fo, matched, jout or other == 'J', first, cover), f'{kind} (the index again: {other})'
        for s1, a1, op in stack_moves(s, alt, 0):
            if op.endswith('PICK') or op.endswith('ROLL'):
                pass                                       # fixed depths over the top items: allowed
            yield (s1, a1, fi, fo, matched, jout, first, cover), op

    def goal(state):
        return state[4] and state[5]                    # the hash matched a commitment, and the dummy left the table

    starts = [(((), (), False, False, False, False, None, cover), (f'pair: {"C over J" if cover else "J over C"}',)) for cover in (True, False)]
    return bfs(starts, lambda st, p: iter([(st, p)]), goal, max_ops, seconds, moves)


# ---------------------------------------------------------------- one scalar selection
def scalar(max_ops=7, seconds=300):
    """The commitments are the top items ('|' under them stands for the rest). Tokens: 'p' the index as fetched,
    'q' clamped, 'S' the scalar's opening, 'h' its hash, 'C' the commitment moved out. Counted: every opcode. The
    commitment must leave the list (ROLL), so that no scalar serves twice."""
    def moves(state):
        s, fp, fs, matched = state
        if len(s) > 6: return
        if not fp: yield (s + ('p',), True, fs, matched), '<d> ROLL (the index)'
        if not fs: yield (s + ('S',), fp, True, matched), '<d> PICK or ROLL (the opening)'
        if s and s[-1] == 'p': yield (s[:-1] + ('q',), fp, fs, matched), '<bound> MIN'
        if s and s[-1] == 'q': yield (s[:-1] + ('C',), fp, fs, matched), 'ROLL (the index: a commitment)'
        if s and s[-1] == 'S': yield (s[:-1] + ('h',), fp, fs, matched), 'HASH160'
        if len(s) >= 2 and set(s[-2:]) == {'h', 'C'} and not matched: yield (s[:-2], fp, fs, True), 'EQUALVERIFY'
        for s1, a1, op in stack_moves(s, (), 0):
            if not a1: yield (s1, fp, fs, matched), op

    return bfs([(((), False, False, False), ('start',))], lambda st, p: iter([(st, p)]), lambda st: st[3], max_ops, seconds, moves)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--out', default=None)
    ap.add_argument('--round-moves', type=int, default=5, help='the end of a subset component: search up to this many '
                    'stack operations (5 takes about 9 minutes; each more about 15 times as long)')
    ap.add_argument('--seconds', type=int, default=3600)
    a = ap.parse_args()
    report = {}

    def show(name, res, fixed_ops, note):
        moves, path, final, seen, complete = res
        report[name] = dict(stack_operations=moves, total_operations=None if moves is None else moves + fixed_ops,
                            path=path, states=seen, complete=complete, note=note)
        what = (f'{moves} operations' if not fixed_ops else f'{moves} stack operations, {moves + fixed_ops} operations in all')
        print(f'\n{name}: ' + (what if moves is not None
                               else 'no solution within the bound') + f'   [{seen:,} states, {"complete" if complete else "stopped by time"}]')
        if path: print('  ' + '\n  '.join(path))
        print(f'  {note}')

    show('gate, S kept (the transaction-only component)', gate(True), 7,
         'fixed: four CHECKSIGVERIFY, one CODESEPARATOR, SIZE and EQUALVERIFY; z1 is the digest from the start')
    show('gate, S not kept', gate(False), 7, 'the same, with S consumed')
    show('end of a subset component', round_end(max_moves=a.round_moves, seconds=a.seconds), 2 + 2 + 1,
         'stack operations on S, T, A, B only; fixed: CODESEPARATOR, two CHECKSIGVERIFY at z0, SIZE and EQUALVERIFY;'
         ' OP_CHECKMULTISIGVERIFY, the openings and the dummy keys counted apart')
    for clamp in (True, False):
        r = opening(clamp)
        show(f'one opening, {"clamped" if clamp else "not clamped"}', r, 0, 'every opcode counted')
    show('one scalar selection', scalar(), 0, 'every opcode counted')
    if a.out:
        json.dump(report, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
