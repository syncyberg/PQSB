"""Differential and non-vacuity checks for the executable Lean prefix model.

The prefix cases use explicitly synthetic crypto. They test stack plumbing and
loading, not SHA/RIPEMD, ECDSA, or acceptance of an entire Bitcoin transaction.
"""
import hashlib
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
from qsb2 import check, p2wsh_tags as tags
from qsb2.script import decode_num, encode_num, push
from qsb2.tx import Input, Tx

requests, expected = [], []
counts = {'codec': 0, 'execution': 0, 'core': 0, 'prefix_positive': 0, 'prefix_negative': 0}


def add(request, result, category):
    requests.append(request)
    expected.append(result)
    counts[category] += 1


def stack_result(stack):
    return 'none' if stack is None else 'some:' + ','.join(b.hex() for b in stack)


def execution(script, stack, result, category='execution'):
    encoded_stack = ','.join(b.hex() for b in stack) if stack else '-'
    add(f'exec {script.hex()} {encoded_stack}', stack_result(result), category)


def core(script, stack, want):
    tx = Tx(2, 0)
    tx.inputs.append(Input('11' * 32, 0, 0xfffffffd, witness=list(reversed(stack)) + [script]))
    tx.outputs.append((99_000, b'\x00\x14' + bytes(20)))
    accepted = check.consensus_output(tx.serialize().hex(), b'\x00\x20' + hashlib.sha256(script).digest(), 100_000)
    assert accepted == want, (script.hex(), stack, want, accepted)
    counts['core'] += 1


check.VERIFIER = str(APP / 'verifier/target/release' / Path(check.VERIFIER).name)
assert Path(check.VERIFIER).is_file(), 'Build the pinned upstream consensus verifier first.'
rng = random.Random(113)
numbers = {0, 1, -1, 127, 128, 255, 256, 32767, 32768, 2147483647, 2147483648,
           -127, -128, -255, -256, -2147483647, -2147483648, 4294967294, -4294967294}
numbers.update(rng.randrange(-(1 << 80), 1 << 80) for _ in range(500))
for number in sorted(numbers):
    add(f'enc {number}', encode_num(number).hex(), 'codec')
byte_cases = {b'', *(bytes([b]) for b in range(256)), *(bytes(n) for n in range(1, 7))}
byte_cases.update(rng.randbytes(rng.randrange(2, 13)) for _ in range(1000))
byte_cases.update(encode_num(number) for number in numbers)
for raw in sorted(byte_cases):
    value = decode_num(raw)
    canonical = encode_num(value)
    small = len(raw) <= 4
    minimal = small and raw == canonical
    add(f'num {raw.hex()}', f'{value}|{canonical.hex()}|{str(small).lower()}|{str(minimal).lower()}', 'codec')

operands = [b'', b'\x00', b'\x80', bytes(4), bytes(3) + b'\x80', bytes(5),
            bytes(4) + b'\x80', b'\x81', b'\x01', b'\xff\xff\xff\x7f', bytes(20)]
for opcode in (0x7a, 0x79):
    for raw in operands:
        valid = len(raw) <= 4 and decode_num(raw) == 0
        result = ([b'payload'] if opcode == 0x7a else [b'payload', b'payload']) if valid else None
        execution(bytes([opcode]), [raw, b'payload'], result)
        core(bytes([opcode, 0x75 if opcode == 0x7a else 0x6d, 0x51]), [raw, b'payload'], valid)

for x, y in ((0, 0), (-1, 1), (127, 128), (-2147483647, 2147483647),
             (2147483647, -2147483647), (2147483648, 0)):
    stack = [encode_num(x), encode_num(y)]
    result = encode_num(y - x) if all(len(b) <= 4 for b in stack) else None
    execution(b'\x94', stack, None if result is None else [result])
    core(b'\x94' + (push(result) + b'\x88\x51' if result is not None else b'\x75\x51'), stack, result is not None)
    # Five-byte arithmetic results are valid data but cannot be read numerically again.
    reread = result is not None and len(result) <= 4
    execution(b'\x94\x90', stack, [encode_num(abs(y - x))] if reread else None)
    core(b'\x94\x90\x75\x51', stack, reread)

for script, stack, result in (
    (b'\x00', [], [b'']), (b'\x53', [], [b'\x03']), (b'\x02\x80\x00', [], [b'\x80\x00']),
    (b'\x02\x01', [], None), (b'\x01', [], None), (b'\xff', [], None),
    (b'\x4c', [], None), (b'\x6d', [b'x'], None), (b'\x94', [b'x'], None),
    (b'\x88', [b'a', b'b'], None), (b'\x88', [b'a', b'a'], []),
    (b'\x90', [b'\x80'], [b'']), (b'\x90', [bytes(5)], None),
):
    execution(script, stack, result)

# Construct a valid schedule using upstream's pool model. The test hash returns
# twenty copies of its input's first byte; signatures accept a 33/65-byte key.
while True:
    order = rng.sample(range(113), 8)
    solution = tags.solve_tags(113, 'AllBlCllllf', '422', order)
    if solution:
        break
aim, depths = solution
pool = [bytes([i + 1]) * 20 for i in range(113)]
for level in (64, 72, 80, 88):
    limits, n, schedule, joins, _ = tags.LEVELS[level]
    script = tags.script_of(pool, bytes(33), limits, schedule, joins)
    prefix = script[:113 * 21 + 107 + 51 + 12]
    witness = [b'ordinary'] + [bytes([aim[g] + 1]) for g in range(3)]
    for i in reversed(range(8)):
        witness.extend([bytes(limits[i]), b'A' * 33, bytes([order[i] + 1]), b'B' * 33, encode_num(depths[i])])
    stack = list(reversed(witness))
    # The first two checks consume copies: the original B, opening, A, T
    # remain for the post-CODESEPARATOR checks.
    remaining = []
    for i in range(1, 8):
        remaining.extend([b'B' * 33, bytes([order[i] + 1]), b'A' * 33, bytes(limits[i])])
    result = [b'B' * 33, bytes([order[0] + 1]), b'A' * 33, bytes(limits[0])] + remaining + [b'ordinary']
    execution(prefix, stack, result, 'prefix_positive')
    bad = list(stack)
    bad[2] = b'\xff'  # Corrupt the first authenticated opening.
    execution(prefix, bad, None, 'prefix_negative')
    execution(prefix, stack[1:], None, 'prefix_negative')
    # Prefix success does not require the later ordinary-signature check.
    execution(prefix, stack[:-1], result[:-1], 'prefix_positive')

proc = subprocess.run(['lake', 'env', 'lean', '--run', '../tests/BytecodeRunner.lean'],
                      cwd=ROOT / 'lean', input='\n'.join(requests) + '\n', text=True,
                      capture_output=True, timeout=180)
assert proc.returncode == 0, proc.stdout + proc.stderr
actual = proc.stdout.splitlines()
assert len(actual) == len(expected), (len(actual), len(expected), proc.stderr)
failures = [(i, requests[i][:180], want, got) for i, (want, got) in enumerate(zip(expected, actual)) if want != got]
print(json.dumps({'counts': counts, 'lean_requests': len(requests), 'mismatches': len(failures),
                  'failures': failures[:10], 'prefix_crypto': 'synthetic; not a cryptographic or full-script test'}, indent=2))
raise SystemExit(bool(failures))
