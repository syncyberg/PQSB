"""Full-script construction and context-sensitive execution regression checks.

The verifier is an explicit allowlist of (scriptCode, signature, public key),
and the hash is synthetic. These are not ECDSA or Core-equivalence tests.
"""
import json
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts/p0'))
from layout import APP, check_upstream

check_upstream()
sys.path.insert(0, str(APP))
from qsb2 import p2wsh_tags as tags
from qsb2.script import encode_num, push, separators_after

requests, expected = [], []
counts = {'generator': 0, 'positive': 0, 'denied_call': 0, 'mutation': 0, 'parser': 0}


def add(request, want, category):
    requests.append(request)
    expected.append(want)
    counts[category] += 1


def stack_hex(stack):
    return ','.join(item.hex() for item in stack) if stack else '-'


def result(stack, context):
    return f'{str(stack == [bytes([1])]).lower()}|{stack_hex(stack) if stack else ""}|{context.hex()}'


def execute(script, stack, allowed, want, category):
    entries = ';'.join(':'.join(item.hex() for item in entry) for entry in allowed) or '-'
    add(f'fullrun {script.hex()} {stack_hex(stack)} {entries}', want, category)


rng = random.Random(11333)
for level in (64, 72, 80, 88):
    limits, n, schedule, joins, _ = tags.LEVELS[level]
    assert (n, schedule, joins) == (113, 'AllBlCllllf', '422')
    # Compressed and uncompressed keys, with separator/check bytes in payloads.
    for fixture in range(16):
        pool = [rng.randbytes(20) for _ in range(n)]
        pool[0] = bytes([0xab, 0xac]) * 10
        pub = bytes([2, 0xab, 0xac]) + rng.randbytes(30 if fixture % 2 == 0 else 62)
        script = tags.script_of(pool, pub, limits, schedule, joins)
        add(f'fullencode {stack_hex(pool)} {limits[0]} {pub.hex()}', script.hex(), 'generator')
        assert len(separators_after(script)) == 8

    while True:
        order = rng.sample(range(n), 8)
        solution = tags.solve_tags(n, schedule, joins, order)
        if solution:
            break
    aim, depths = solution
    pool = [bytes([i + 1]) * 20 for i in range(n)]
    pub = bytes([2, 0xab, 0xac]) + rng.randbytes(30)
    script = tags.script_of(pool, pub, limits, schedule, joins)
    suffixes = [script[offset:] for offset in separators_after(script)]
    assert len(suffixes) == 8
    ordinary = b'ordinary'
    frames = [(bytes([0x30 + i]) * 33, bytes([order[i] + 1]),
               bytes([0x40 + i]) * 33, bytes([0xa0 + i]) * limits[i]) for i in range(8)]
    witness = [ordinary] + [bytes([aim[g] + 1]) for g in range(3)]
    for i in reversed(range(8)):
        b, opening, a, short = frames[i]
        witness.extend([short, a, opening, b, encode_num(depths[i])])
    stack = list(reversed(witness))
    allowed = []
    for i, (b, opening, a, short) in enumerate(frames):
        before = script if i == 0 else suffixes[i - 1]
        after = suffixes[i]
        allowed.extend([(before, opening, a), (before, short, b),
                        (after, opening, b), (after, short, a)])
    allowed.append((suffixes[-1], ordinary, pub))
    assert len(set(allowed)) == 33
    execute(script, stack, allowed, result([b'\x01'], suffixes[-1]), 'positive')
    for denied in range(33):
        # CHECKSIG returns false; CHECKSIGVERIFY aborts execution.
        want = result([b''], suffixes[-1]) if denied == 32 else 'none'
        execute(script, stack, allowed[:denied] + allowed[denied + 1:], want, 'denied_call')
    for i in (0, 2, 16, 30):
        wrong = list(allowed)
        context, signature, key = wrong[i]
        wrong[i] = (context + b'\x00', signature, key)
        execute(script, stack, wrong, 'none', 'mutation')
    execute(script, stack[:-1], allowed, 'none', 'mutation')
    execute(script, stack + [b'extra'], allowed, result([b'\x01', b'extra'], suffixes[-1]), 'mutation')
    for index, replacement in ((0, bytes(5)), (2, b'\xff'), (4, frames[0][3][1:]), (36, bytes(32))):
        bad = list(stack)
        bad[index] = replacement
        execute(script, bad, allowed, 'none', 'mutation')
    execute(script[:-2], stack, allowed, 'none', 'mutation')

# Direct-push payload bytes cannot change the signature context. A real
# separator must change it, including when the remaining suffix is very short.
pub = bytes([2, 0xab, 0xac]) + bytes(30)
signature = b'signature'
plain = push(pub) + b'\xac'
separated = b'\xab' + plain
execute(plain, [signature], [(plain, signature, pub)], result([b'\x01'], plain), 'parser')
execute(plain, [signature], [(plain[3:], signature, pub)], result([b''], plain), 'parser')
execute(separated, [signature], [(plain, signature, pub)], result([b'\x01'], plain), 'parser')
execute(separated, [signature], [(separated, signature, pub)], result([b''], plain), 'parser')
execute(plain, [], [], 'none', 'parser')
for malformed in (b'\x02\xab', b'\x21' + pub[:-1], b'\x4c', b'\xff'):
    execute(malformed, [], [], 'none', 'parser')

proc = subprocess.run(['lake', 'env', 'lean', '--run', '../tests/BytecodeRunner.lean'],
                      cwd=ROOT / 'lean', input='\n'.join(requests) + '\n', text=True,
                      capture_output=True, timeout=180)
assert proc.returncode == 0, proc.stdout + proc.stderr
actual = proc.stdout.splitlines()
assert len(actual) == len(expected), (len(actual), len(expected), proc.stderr)
failures = [(i, requests[i][:100], want, got)
            for i, (want, got) in enumerate(zip(expected, actual)) if want != got]
print(json.dumps({'counts': counts, 'lean_requests': len(requests), 'mismatches': len(failures),
                  'failures': failures[:10], 'crypto': 'synthetic allowlist; no ECDSA or Core equivalence'}, indent=2))
raise SystemExit(bool(failures))
