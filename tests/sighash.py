"""Byte-level BIP143 tests and independent Bitcoin Core consensus fixtures.

Lean's hash parameter is fed an exact-input SHA256d oracle. The tests therefore
check serialization and hash-input selection, not a Lean SHA implementation.
Real Core signatures cover every hash-type byte, including undefined base modes.
This is finite regression evidence, not a Core-to-Lean refinement proof.
"""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import random
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts/p0'))
from layout import APP, check_upstream

check_upstream()
sys.path.insert(0, str(APP))
from qsb2 import ecc
from qsb2.script import push
from qsb2.tx import Input, Tx

requests, expected, core_requests, core_expected = [], [], [], []
counts = {'compact_size': 0, 'little_endian': 0, 'preimage': 0, 'invalid_index': 0,
          'core_all_modes': 0, 'core_mutations': 0, 'core_single_missing': 0,
          'core_separator': 0, 'core_pair_permutation': 0}
rng = random.Random(1134225)
ZERO = bytes(32)


def sha256d(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def compact_size(value):
    if value < 253:
        return bytes([value])
    if value < 1 << 16:
        return b'\xfd' + value.to_bytes(2, 'little')
    if value < 1 << 32:
        return b'\xfe' + value.to_bytes(4, 'little')
    return b'\xff' + value.to_bytes(8, 'little')


def outpoint(item):
    return bytes.fromhex(item.txid)[::-1] + struct.pack('<I', item.vout)


def output_bytes(item):
    value, script = item
    return struct.pack('<Q', value) + compact_size(len(script)) + script


def bip143(tx, index, script_code, amount, mode):
    """Independent preimage assembly; return the exact inputs to the hash oracle."""
    base = mode & 31
    anyone = bool(mode & 128)
    oracle = {}

    def hashed(data):
        result = sha256d(data)
        oracle[data] = result
        return result

    previous = ZERO if anyone else hashed(b''.join(outpoint(item) for item in tx.inputs))
    sequences = ZERO if anyone or base in (2, 3) else hashed(
        b''.join(struct.pack('<I', item.sequence) for item in tx.inputs))
    if base == 2:
        outputs = ZERO
    elif base == 3:
        outputs = hashed(output_bytes(tx.outputs[index])) if index < len(tx.outputs) else ZERO
    else:
        outputs = hashed(b''.join(output_bytes(item) for item in tx.outputs))
    current = tx.inputs[index]
    result = (struct.pack('<I', tx.version & 0xffffffff) + previous + sequences + outpoint(current)
              + compact_size(len(script_code)) + script_code + struct.pack('<QI', amount, current.sequence)
              + outputs + struct.pack('<II', tx.locktime, mode))
    return result, oracle


def fixture(output_count=3):
    tx = Tx(2, 499_999_999)
    tx.inputs = [Input(f'{i + 17:064x}', i + 3,
                       0x80000100 + i) for i in range(3)]
    tx.outputs = [(90_001 + i, bytes([0x51 + i]) + bytes([i]) * (2 + 19 * i))
                  for i in range(output_count)]
    return tx


def add(command, want, category):
    requests.append(command)
    expected.append(want)
    counts[category] += 1


def lean_preimage(tx, index, script_code, amount, mode):
    valid = index < len(tx.inputs)
    want, hashes = bip143(tx, index, script_code, amount, mode) if valid else (None, {})
    inputs = ';'.join(f'{bytes.fromhex(item.txid)[::-1].hex()}:{item.vout}:{item.sequence}'
                      for item in tx.inputs) or '-'
    outputs = ';'.join(f'{value}:{script.hex()}' for value, script in tx.outputs) or '-'
    oracle = ';'.join(f'{data.hex()}:{digest.hex()}' for data, digest in hashes.items()) or '-'
    add(f'preimage {tx.version & 0xffffffff} {tx.locktime} {index} {amount} {mode} '
        f'{script_code.hex()} {inputs} {outputs} {oracle}',
        want.hex() if valid else 'none', 'preimage' if valid else 'invalid_index')
    if mode == 1 and valid:
        # The pinned upstream implementation only provides SIGHASH_ALL.
        assert want == tx.bip143_preimage(index, script_code, amount)


def core(script, tx, index, amount, want, category):
    spk = b'\x00\x20' + hashlib.sha256(script).digest()
    core_requests.append(f'{spk.hex()} {amount} {tx.serialize().hex()} {index}')
    core_expected.append('1' if want else '0')
    counts[category] += 1


def signed(tx, index, script, script_code, amount, mode, secret=11):
    preimage, _ = bip143(tx, index, script_code, amount, mode)
    digest = int.from_bytes(sha256d(preimage), 'big')
    signature = ecc.der(*ecc.sign(secret, digest), mode)
    tx.inputs[index].witness = [signature, script]
    return signature


# Check every branch boundary independently of transaction allocation sizes.
for value in (0, 1, 252, 253, 254, 255, 256, 65534, 65535, 65536, 65537,
              (1 << 32) - 1, 1 << 32, (1 << 32) + 1, (1 << 64) - 1):
    add(f'compact {value}', compact_size(value).hex(), 'compact_size')
for width in (0, 1, 2, 4, 8):
    for value in (0, 1, 127, 128, 255, 256, 65535, 65536, (1 << 32) - 1, (1 << 64) - 1):
        add(f'le {width} {value}', (value % (1 << (8 * width))).to_bytes(width, 'little').hex(), 'little_endian')

# Full mode coverage at different input positions, with and without a matching
# SINGLE output. Pushed separator bytes and remaining separators stay literal.
for mode in range(256):
    for output_count in (0, 1, 3):
        tx = fixture(output_count)
        for index in (0, 2):
            lean_preimage(tx, index, b'\x01\xab\x75\xab\x51\xab', 100_000 + index, mode)

# Scripts near CompactSize boundaries, including output-script framing. These
# are serialization cases; oversized scripts are not claimed consensus spends.
for size in (0, 1, 75, 76, 252, 253, 254, 65535, 65536):
    tx = fixture()
    tx.outputs[1] = (123_456, bytes([0x51]) * size)
    for mode in (1, 2, 3, 0x81, 0x82, 0x83):
        lean_preimage(tx, 1, bytes([0xab]) * size, 100_001, mode)
for _ in range(64):
    tx = fixture(rng.randrange(4))
    tx.version = rng.randrange(-(1 << 31), 1 << 31)
    tx.locktime = rng.randrange(1 << 32)
    for item in tx.inputs:
        item.txid = rng.randbytes(32).hex()
        item.vout, item.sequence = rng.randrange(1 << 32), rng.randrange(1 << 32)
    lean_preimage(tx, rng.randrange(3), rng.randbytes(rng.randrange(80)), rng.randrange(1 << 63), rng.randrange(256))
lean_preimage(fixture(), 3, b'', 0, 1)
lean_preimage(Tx(), 0, b'', 0, 1)

# Real signatures demonstrate that undefined base modes use ALL's component
# selection while retaining the entire original hash-type byte in the digest.
public = ecc.compress(ecc.mul(11))
script = push(public) + b'\xac'
for mode in range(256):
    tx = fixture()
    index, amount = 1, 100_000
    signature = signed(tx, index, script, script, amount, mode)
    core(script, tx, index, amount, True, 'core_all_modes')
    base, anyone = mode & 31, bool(mode & 128)

    bad = deepcopy(tx)
    bad.inputs[index].witness[0] = signature[:-1] + bytes([mode ^ 0x20])
    core(script, bad, index, amount, False, 'core_mutations')
    bad = deepcopy(tx)
    bad.inputs[0].vout += 1
    core(script, bad, index, amount, anyone, 'core_mutations')
    bad = deepcopy(tx)
    bad.inputs[0].sequence += 1
    core(script, bad, index, amount, anyone or base in (2, 3), 'core_mutations')
    bad = deepcopy(tx)
    value, output_script = bad.outputs[0]
    bad.outputs[0] = value + 1, output_script
    core(script, bad, index, amount, base in (2, 3), 'core_mutations')
    bad = deepcopy(tx)
    value, output_script = bad.outputs[index]
    bad.outputs[index] = value + 1, output_script
    core(script, bad, index, amount, base == 2, 'core_mutations')
    bad = deepcopy(tx)
    bad.inputs[index].sequence += 1
    core(script, bad, index, amount, False, 'core_mutations')
    core(script, tx, index, amount + 1, False, 'core_mutations')

for mode in range(3, 256, 32):
    tx = fixture(1)
    signature = signed(tx, 2, script, script, 100_000, mode)
    preimage, _ = bip143(tx, 2, script, 100_000, mode)
    assert preimage[-40:-8] == ZERO
    assert sha256d(preimage) != b'\x01' + bytes(31)
    core(script, tx, 2, 100_000, True, 'core_single_missing')
    tx.outputs[0] = (1, b'\x51')
    core(script, tx, 2, 100_000, True, 'core_single_missing')
    # Legacy SINGLE's special digest must not validate a SegWit v0 signature.
    tx.inputs[2].witness[0] = ecc.der(*ecc.sign(11, 1 << 248), mode)
    core(script, tx, 2, 100_000, False, 'core_single_missing')

# The signature context starts after the last executed separator, includes
# separators still to execute, and does not treat pushed 0xab as a separator.
suffix = push(public) + b'\xac\xab'
separator_script = push(b'\xab') + b'\x75\xab' + suffix
for mode in (0, 1, 2, 3, 0x81, 0x82, 0x83, 0xff):
    tx = fixture()
    signed(tx, 1, separator_script, suffix, 100_000, mode)
    lean_preimage(tx, 1, suffix, 100_000, mode)
    core(separator_script, tx, 1, 100_000, True, 'core_separator')
    for wrong_suffix in (separator_script, suffix[:-1]):
        signed(tx, 1, separator_script, wrong_suffix, 100_000, mode)
        core(separator_script, tx, 1, 100_000, False, 'core_separator')

# SINGLE|ANYONECANPAY does not separately commit the input's position. Swapping
# the matched input/output pair preserves its digest; ordinary SINGLE does not.
for mode in (3, 0x23, 0x83, 0xa3):
    tx = fixture()
    signed(tx, 1, script, script, 100_000, mode)
    tx.inputs[1], tx.inputs[2] = tx.inputs[2], tx.inputs[1]
    tx.outputs[1], tx.outputs[2] = tx.outputs[2], tx.outputs[1]
    core(script, tx, 2, 100_000, bool(mode & 128), 'core_pair_permutation')

proc = subprocess.run(['lake', 'env', 'lean', '--run', '../tests/SighashRunner.lean'],
                      cwd=ROOT / 'lean', input='\n'.join(requests) + '\n', text=True,
                      capture_output=True, timeout=300)
assert proc.returncode == 0, proc.stdout + proc.stderr
actual = proc.stdout.splitlines()
assert len(actual) == len(expected), (len(actual), len(expected), proc.stderr)
failures = [(i, requests[i][:150], want[:200], got[:200])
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
                  'scope': 'Lean serialization with an external SHA256d oracle; real Core ECDSA signatures for all 256 hash-type bytes'}, indent=2))
raise SystemExit(bool(failures or core_failures))
