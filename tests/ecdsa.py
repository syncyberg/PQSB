"""Validate the proved ECDSA algorithm in explicitly synthetic group models.

The toy group is additive ZMod 11, with an even coordinate map. Full scripts
use additive ZMod n, a constant coordinate map, and constant hashes. Neither
is secp256k1. These tests exercise the algorithm and composed backend; they
provide no concrete curve, cryptographic, or Bitcoin Core assurance.
"""
import itertools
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
from qsb2 import ecc, p2wsh_tags as tags
from qsb2.script import encode_num, separators_after

requests, expected = [], []
counts = {'toy_cases': 0, 'toy_positive': 0, 'toy_zero_key': 0, 'toy_zero_r': 0,
          'toy_zero_s': 0, 'toy_infinity': 0, 'toy_x_mismatch': 0,
          'full_positive': 0, 'full_rejection': 0, 'message_rejection': 0}


def toy_verify(key, message, r, s):
    if key == 0:
        return False, 'toy_zero_key'
    if r == 0:
        return False, 'toy_zero_r'
    if s == 0:
        return False, 'toy_zero_s'
    point = ((message + r * key) * pow(s, -1, 11)) % 11
    if point == 0:
        return False, 'toy_infinity'
    if min(point, 11 - point) != r:
        return False, 'toy_x_mismatch'
    return True, 'toy_positive'


for key, message, r, s in itertools.product(range(11), repeat=4):
    accepted, category = toy_verify(key, message, r, s)
    normalized, _ = toy_verify(key, message, r, 11 - s if s > 5 else s)
    assert accepted == normalized
    requests.append(f'toy {key} {message} {r} {s}')
    expected.append(f'{str(accepted).lower()}|{str(normalized).lower()}')
    counts['toy_cases'] += 1
    counts[category] += 1


def full(script, witness, message, want, category):
    requests.append(f'full {message} {script.hex()} {",".join(item.hex() for item in witness)}')
    expected.append(want)
    counts[category] += 1


rng = random.Random(1134225)
fixed_r = 1 << 248
special_key = (-pow(fixed_r, -1, ecc.N)) % ecc.N
for level in (64, 72, 80, 88):
    limits, n, schedule, joins, _ = tags.LEVELS[level]
    while True:
        order = rng.sample(range(n), 8)
        solution = tags.solve_tags(n, schedule, joins, order)
        if solution:
            break
    _, depths = solution
    pool = [b'\x30' * 20] * n
    opening = [ecc.der(fixed_r, i + 1, (0, 1, 2, 3, 0x81, 0x82, 0x83, 0xff)[i]) for i in range(8)]
    short = [ecc.der(fixed_r, 1 << (8 * (limit - 40))) for limit in limits]
    assert [len(raw) for raw in short] == list(limits)
    keys_a = [b'\x02' + (special_key if i == 0 else i + 1).to_bytes(32, 'big') for i in range(8)]
    keys_b = [b'\x02' + (i + 9).to_bytes(32, 'big') for i in range(8)]
    public = b'\x02' + (1).to_bytes(32, 'big')
    ordinary = ecc.der(fixed_r, ecc.N - 1)
    script = tags.script_of(pool, public, limits, schedule, joins)
    contexts = [script[offset:] for offset in separators_after(script)]
    bottom_first = [ordinary, b'\x30\x01', b'\x30\x02', b'\x30\x03']
    for i in reversed(range(8)):
        bottom_first += [short[i], keys_a[i], opening[i], keys_b[i], encode_num(depths[i])]
    witness = list(reversed(bottom_first))
    full(script, witness, 0, 'true|' + contexts[-1].hex(), 'full_positive')
    # With r*Q = -1, changing the message from zero to one forces the first
    # verification point to infinity; no allowlist or signature hook is used.
    full(script, witness, 1, 'none', 'message_rejection')
    for gate in range(8):
        for offset, replacement in (
            (1, b'\x02' + bytes(32)),
            (1, b'\x02' + ecc.N.to_bytes(32, 'big')),
            (3, b'\x03' + (1).to_bytes(32, 'big')),
            (2, ecc.der(fixed_r + 1, 1)),
            (2, ecc.der(0, 1)),
            (2, ecc.der(ecc.N, 1)),
            (2, ecc.der(fixed_r, 0)),
            (2, ecc.der(fixed_r, ecc.N)),
            (4, ecc.der(fixed_r + 1, 1 << (8 * (limits[gate] - 40)))),
        ):
            bad = list(witness)
            bad[5 * gate + offset] = replacement
            full(script, bad, 0, 'none', 'full_rejection')
    for ordinary_bad in (ecc.der(fixed_r + 1, 1), ecc.der(fixed_r, 0), ecc.der(fixed_r, ecc.N)):
        bad = list(witness)
        bad[-1] = ordinary_bad
        full(script, bad, 0, 'false|' + contexts[-1].hex(), 'full_rejection')

proc = subprocess.run(['lake', 'env', 'lean', '--run', '../tests/ECDSARunner.lean'],
                      cwd=ROOT / 'lean', input='\n'.join(requests) + '\n', text=True,
                      capture_output=True, timeout=240)
assert proc.returncode == 0, proc.stdout + proc.stderr
actual = proc.stdout.splitlines()
assert len(actual) == len(expected), (len(actual), len(expected), proc.stderr)
failures = [(i, requests[i][:100], want[:160], got[:160])
            for i, (want, got) in enumerate(zip(expected, actual)) if want != got]
print(json.dumps({'counts': counts, 'lean_requests': len(requests), 'mismatches': len(failures),
                  'failures': failures[:10],
                  'scope': 'Exhaustive toy additive group plus synthetic full PQSB execution; no secp256k1 or Core claim'}, indent=2))
raise SystemExit(bool(failures))
