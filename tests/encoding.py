"""Differential checks for the concrete signature and public-key frontend.

DER syntax is compared with pinned Python and Bitcoin Core consensus. Real
ECDSA fixtures exercise Core, but the Lean full-script tests use a synthetic
backend. These tests do not prove a Core-to-Lean or ECDSA-to-ECV refinement.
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
from qsb2 import ecc, p2wsh_tags as tags
from qsb2.script import encode_num, is_strict_der, push, separators_after
from qsb2.tx import Input, Tx

rng = random.Random(1134224)
requests, expected, core_requests, core_expected = [], [], [], []
counts = {'der': 0, 'key': 0, 'parsed_positive': 0, 'parsed_rejection': 0,
          'core_der': 0, 'core_ecdsa': 0}


def add(command, result, category):
    requests.append(command)
    expected.append(result)
    counts[category] += 1


def signature(raw):
    if not is_strict_der(raw):
        result = 'none'
    else:
        r, s, mode = ecc.parse_der(raw)
        assert ecc.der(r, s, mode) == raw
        bounded = 0 < r < ecc.N and 0 < s < ecc.N
        result = f'{r}|{s}|{mode}|{ecc.der_len(r)}|{ecc.der_len(s)}|{raw.hex()}|{str(bounded).lower()}'
    add(f'der {raw.hex()}', result, 'der')


def key(raw):
    valid = (len(raw) == 33 and raw[0] in (2, 3)) or (
        len(raw) == 65 and (raw[0] == 4 or (raw[0] in (6, 7) and raw[-1] % 2 == raw[0] % 2)))
    result = f'{raw[0]}|{raw[1:33].hex()}|{raw[33:].hex() if len(raw) == 65 else "-"}|{raw.hex()}' if valid else 'none'
    add(f'key {raw.hex()}', result, 'key')


def transaction(script, stack):
    tx = Tx(2, 0)
    tx.inputs.append(Input('11' * 32, 0, 0xfffffffd, witness=stack + [script]))
    tx.outputs.append((99_000, b'\x00\x14' + bytes(20)))
    return tx


def core(script, tx, want, category):
    spk = b'\x00\x20' + hashlib.sha256(script).digest()
    core_requests.append(f'{spk.hex()} 100000 {tx.serialize().hex()} 0')
    core_expected.append('1' if want else '0')
    counts[category] += 1


# Include zero, the curve order, sign-padding boundaries, and syntactically
# legal integers too large for secp256k1. All 256 hash-type bytes are retained.
numbers = [0, 1, 127, 128, 255, 256, (1 << 255) - 1, 1 << 255,
           ecc.N - 1, ecc.N, ecc.N + 1, 1 << 264, 1 << 504]
der_cases = {b'', *[ecc.der(1, 128, mode) for mode in range(256)]}
der_cases.update(ecc.der(r, s) for r in numbers for s in numbers)
seeds = [ecc.der(0, 1), ecc.der(128, 256), ecc.der(ecc.N - 1, ecc.N - 1)]
for seed in seeds:
    der_cases.update(seed[:i] for i in range(len(seed)))
    for i in range(len(seed)):
        for value in (0, 1, 2, 0x30, 0x7f, 0x80, 0xff):
            der_cases.add(seed[:i] + bytes([value]) + seed[i + 1:])
    der_cases.add(seed + b'\x00')
for _ in range(800):
    r, s = rng.getrandbits(rng.randrange(0, 265)), rng.getrandbits(rng.randrange(0, 265))
    der_cases.add(ecc.der(r, s, rng.randrange(256)))
    der_cases.add(rng.randbytes(rng.randrange(0, 78)))

# An invalid public key forces CHECKSIG false. NOT then accepts exactly the
# encodings that pass DERSIG, plus the consensus empty-signature exception.
syntax_script = push(bytes(33)) + b'\xac\x91'
for raw in sorted(der_cases):
    signature(raw)
    core(syntax_script, transaction(syntax_script, [raw]), raw == b'' or is_strict_der(raw), 'core_der')

key_cases = {b''}
for header in range(256):
    for length in (0, 31, 32, 33, 63, 64, 65):
        key_cases.add(bytes([header]) + bytes(length))
        if length == 64:
            key_cases.add(bytes([header]) + bytes(63) + b'\x01')
key_cases.update(rng.randbytes(rng.randrange(0, 70)) for _ in range(300))
for raw in sorted(key_cases):
    key(raw)

# Real ECDSA transactions independently verify consensus acceptance of
# compressed, uncompressed, and correctly matched hybrid keys, with high S.
for secret in (1, 2, 3, 7):
    point = ecc.mul(secret)
    xy = point[0].to_bytes(32, 'big') + point[1].to_bytes(32, 'big')
    keys = [ecc.compress(point), b'\x04' + xy, bytes([6 + point[1] % 2]) + xy]
    for public in keys:
        key(public)
        script = push(public) + b'\xac'
        tx = transaction(script, [])
        r, s = ecc.sign(secret, tx.bip143_digest(0, script, 100_000))
        for scalar_s in (s, ecc.N - s):
            raw = ecc.der(r, scalar_s)
            signature(raw)
            tx.inputs[0].witness = [raw, script]
            core(script, tx, True, 'core_ecdsa')
        for raw in (ecc.der(0, s), ecc.der(ecc.N, s), ecc.der(r, 0), ecc.der(r, ecc.N),
                    ecc.der(r, s)[:-1], b'\x31' + ecc.der(r, s)[1:]):
            tx.inputs[0].witness = [raw, script]
            core(script, tx, False, 'core_ecdsa')
    # Sign the exact script even for malformed keys, so the rejection is not
    # explained merely by changing the message after signing.
    for public in (bytes([7 - point[1] % 2]) + xy, keys[0][:-1], keys[1] + b'\x00',
                   b'\x02' + bytes([0xff]) * 32, b'\x04' + bytes(64)):
        key(public)
        script = push(public) + b'\xac'
        tx = transaction(script, [])
        raw = ecc.der(*ecc.sign(secret, tx.bip143_digest(0, script, 100_000)))
        tx.inputs[0].witness = [raw, script]
        core(script, tx, False, 'core_ecdsa')


def parsed_run(script, witness, allowed, want):
    entries = ';'.join(':'.join(item.hex() for item in entry) for entry in allowed)
    add(f'parsedrun {script.hex()} {",".join(item.hex() for item in witness)} {entries}',
        want, 'parsed_positive' if want.startswith('true') else 'parsed_rejection')


# Accepted witnesses ensure the parser-backed top theorem is non-vacuous in
# its abstract backend model. Every full-script case uses a synthetic hash
# and signature allowlist; even invalid curve points may pass that backend.
for level in (64, 72, 80, 88):
    limits, n, schedule, joins, _ = tags.LEVELS[level]
    while True:
        order = rng.sample(range(n), 8)
        solution = tags.solve_tags(n, schedule, joins, order)
        if solution:
            break
    _, depths = solution
    pool = [b'\x30' * 20] * n
    opening = [ecc.der(i + 1, i + 128, (0, 1, 2, 3, 0x81, 0x82, 0x83, 0xff)[i]) for i in range(8)]
    short = [ecc.der(1 << 248, 1 << (8 * (limit - 40))) for limit in limits]
    assert [len(raw) for raw in short] == list(limits)
    keys_a = [b'\x02' + bytes([i]) * 32 for i in range(8)]
    keys_b = [b'\x04' + bytes([i]) * 64 for i in range(8)]
    public = ecc.compress(ecc.mul(1))
    ordinary = ecc.der(17, ecc.N - 1)
    script = tags.script_of(pool, public, limits, schedule, joins)
    contexts = [script[offset:] for offset in separators_after(script)]
    allowed = []
    for i in range(8):
        before = script if i == 0 else contexts[i - 1]
        allowed += [(before, opening[i], keys_a[i]), (before, short[i], keys_b[i]),
                    (contexts[i], opening[i], keys_b[i]), (contexts[i], short[i], keys_a[i])]
    allowed.append((contexts[-1], ordinary, public))
    bottom_first = [ordinary, b'\x30\x01', b'\x30\x02', b'\x30\x03']
    for i in reversed(range(8)):
        bottom_first += [short[i], keys_a[i], opening[i], keys_b[i], encode_num(depths[i])]
    witness = list(reversed(bottom_first))
    parsed_run(script, witness, allowed, 'true|01|' + contexts[-1].hex())
    # Every mutated operand remains on the allowlist; rejection must come
    # from parsing, scalar bounds, or the script's signature-size check.
    for i in range(8):
        for offset, replacement in ((2, b'\x30\x00'), (2, ecc.der(0, 1)), (2, ecc.der(ecc.N, 1)),
                                    (2, ecc.der(1, 0)), (2, ecc.der(1, ecc.N)),
                                    (1, b'\x05' + bytes(64)), (1, b'\x07' + bytes(64)),
                                    (3, b'\x02' + bytes(31)), (4, ecc.der(1, 1))):
            index = 5 * i + offset
            old = witness[index]
            bad = list(witness)
            bad[index] = replacement
            changed = [(ctx, replacement if sig == old else sig, replacement if pub == old else pub)
                       for ctx, sig, pub in allowed]
            parsed_run(script, bad, changed, 'none')

proc = subprocess.run(['lake', 'env', 'lean', '--run', '../tests/BytecodeRunner.lean'],
                      cwd=ROOT / 'lean', input='\n'.join(requests) + '\n', text=True,
                      capture_output=True, timeout=240)
assert proc.returncode == 0, proc.stdout + proc.stderr
actual = proc.stdout.splitlines()
assert len(actual) == len(expected), (len(actual), len(expected), proc.stderr)
failures = [(i, requests[i][:100], want[:160], got[:160])
            for i, (want, got) in enumerate(zip(expected, actual)) if want != got]

verifier = APP / 'verifier/target/release/qsb_verify'
assert verifier.is_file(), 'Build the pinned upstream consensus verifier first.'
proc = subprocess.run([str(verifier)], input='\n'.join(core_requests) + '\n', text=True,
                      capture_output=True, timeout=180)
assert proc.returncode == 0, proc.stdout + proc.stderr
actual = proc.stdout.splitlines()
assert len(actual) == len(core_expected), (len(actual), len(core_expected))
core_failures = [(i, want, got) for i, (want, got) in enumerate(zip(core_expected, actual)) if want != got]
print(json.dumps({'counts': counts, 'lean_requests': len(requests), 'core_requests': len(core_requests),
                  'mismatches': len(failures) + len(core_failures), 'failures': failures[:10],
                  'core_failures': core_failures[:10],
                  'core_flags': 'VERIFY_ALL_PRE_TAPROOT; no relay-policy flags',
                  'scope': 'Core DER oracle and real ECDSA fixtures; Lean full scripts use a synthetic backend'}, indent=2))
raise SystemExit(bool(failures or core_failures))
