"""Wire decoding, exact field projection, and input/UTXO association checks.

Core parsing is classified by its dedicated API error code, independently of
script success. This is finite correspondence evidence, not a Core refinement
proof. The Lean decoder deliberately excludes empty-input records. Concrete
spend fixtures use the verified straight-line PQSB Script instruction subset.
"""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import random
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts/p0'))
from layout import APP, check_upstream

check_upstream()
sys.path.insert(0, str(APP))
from qsb2.tx import Input, Tx
from qsb2 import ecc
from qsb2.script import push

rng = random.Random(1134227)
requests, expected, raw_cases, raw_expected = [], [], [], []
native_requests, native_expected = [], []
spend_categories = {}
counts = {'valid_wire': 0, 'invalid_wire': 0, 'prepared': 0, 'prepare_rejection': 0,
          'upstream_serialization': 0}


def compact(value):
    if value < 253:
        return bytes([value])
    width = 2 if value < 65536 else 4 if value < 1 << 32 else 8
    return bytes([253 if width == 2 else 254 if width == 4 else 255]) + value.to_bytes(width, 'little')


def script_bytes(script):
    return compact(len(script)) + script


def serialize(tx):
    raw = tx['version'].to_bytes(4, 'little') + (b'\x00\x01' if tx['has_witness'] else b'')
    raw += compact(len(tx['inputs']))
    for item in tx['inputs']:
        raw += item['hash'] + item['index'].to_bytes(4, 'little')
        raw += script_bytes(item['script']) + item['sequence'].to_bytes(4, 'little')
    raw += compact(len(tx['outputs']))
    for value, script in tx['outputs']:
        raw += value.to_bytes(8, 'little') + script_bytes(script)
    if tx['has_witness']:
        for witness in tx['witnesses']:
            raw += compact(len(witness)) + b''.join(script_bytes(item) for item in witness)
    return raw + tx['locktime'].to_bytes(4, 'little')


class Reader:
    def __init__(self, raw):
        self.raw, self.position = raw, 0

    def take(self, length):
        if length > len(self.raw) - self.position:
            raise ValueError('truncated field')
        result = self.raw[self.position:self.position + length]
        self.position += length
        return result

    def integer(self, width):
        return int.from_bytes(self.take(width), 'little')

    def compact(self):
        prefix = self.integer(1)
        if prefix < 253:
            return prefix
        width = {253: 2, 254: 4, 255: 8}[prefix]
        value = self.integer(width)
        if value < {2: 253, 4: 65536, 8: 1 << 32}[width]:
            raise ValueError('nonminimal CompactSize')
        return value

    def script(self):
        return self.take(self.compact())


def parse(raw):
    try:
        reader = Reader(raw)
        version = reader.integer(4)
        count = reader.compact()
        witness = count == 0
        if witness:
            if reader.integer(1) != 1:
                return None
            count = reader.compact()
        if not count:
            return None
        inputs = []
        for _ in range(count):
            inputs.append({'hash': reader.take(32), 'index': reader.integer(4),
                           'script': reader.script(), 'sequence': reader.integer(4)})
        outputs = [(reader.integer(8), reader.script()) for _ in range(reader.compact())]
        witnesses = [[reader.script() for _ in range(reader.compact())] for _ in inputs] if witness else [[] for _ in inputs]
        locktime = reader.integer(4)
        if reader.position != len(raw) or witness and not any(witnesses):
            return None
        return {'version': version, 'inputs': inputs, 'outputs': outputs, 'witnesses': witnesses,
                'locktime': locktime, 'has_witness': witness}
    except (ValueError, IndexError):
        return None


def hex_text(value):
    return value.hex() or '-'


def witness_text(witness):
    return ','.join(hex_text(item) for item in witness) if witness else '_'


def summary(tx):
    ins = ';'.join(f'{i["hash"].hex()}#{i["index"]}#{i["sequence"]}#{hex_text(i["script"])}' for i in tx['inputs'])
    outs = ';'.join(f'{value}#{hex_text(script)}' for value, script in tx['outputs'])
    witnesses = ';'.join(witness_text(witness) for witness in tx['witnesses'])
    return f'{serialize(tx).hex()}|{tx["version"]}|{tx["locktime"]}|{str(tx["has_witness"]).lower()}|{ins}|{outs}|{witnesses}'


def add_raw(raw):
    tx = parse(raw)
    requests.append('decode ' + hex_text(raw))
    expected.append('none' if tx is None else summary(tx))
    raw_cases.append(hex_text(raw))
    raw_expected.append(tx is not None)
    counts['valid_wire' if tx is not None else 'invalid_wire'] += 1


fixtures = []
for case in range(72):
    n = 1 + case % 4
    inputs = [{'hash': rng.randbytes(32), 'index': rng.randrange(1 << 32),
               'script': rng.randbytes((0, 1, 32, 75, 252, 253)[(case + i) % 6]),
               'sequence': rng.randrange(1 << 32)} for i in range(n)]
    witnesses = [[rng.randbytes((0, 1, 32, 253)[(case + i + j) % 4]) for j in range((case + i) % 4)]
                 for i in range(n)] if case % 3 else [[] for _ in range(n)]
    tx = {'version': (0, 1, 2, 0x80000000, 0xffffffff)[case % 5], 'inputs': inputs,
          'outputs': [(rng.randrange(1 << 64), rng.randbytes((0, 1, 252, 253)[(case + j) % 4])) for j in range(case % 4)],
          'witnesses': witnesses, 'locktime': rng.randrange(1 << 32), 'has_witness': any(witnesses)}
    fixtures.append(tx)

# CompactSize transitions in all list and byte-string positions.
for count in (252, 253):
    item = {'hash': bytes(32), 'index': 0xffffffff, 'script': b'', 'sequence': 0}
    fixtures.append({'version': 2, 'inputs': [item] * count, 'outputs': [(0, b'')] * count,
                     'witnesses': [[b''] * count] + [[] for _ in range(count - 1)],
                     'locktime': 0, 'has_witness': True})
for length in (520, 65535, 65536):
    script = bytes([length % 251]) * length
    fixtures.append({'version': 2, 'inputs': [{'hash': bytes(32), 'index': 0, 'script': script, 'sequence': 1}],
                     'outputs': [(0xffffffffffffffff, script)], 'witnesses': [[b'', script]],
                     'locktime': 0xffffffff, 'has_witness': True})

for tx in fixtures:
    raw = serialize(tx)
    assert parse(raw) == tx
    # Check the independent fixture serializer against the unchanged upstream.
    version = tx['version'] if tx['version'] < 1 << 31 else tx['version'] - (1 << 32)
    upstream = Tx(version, tx['locktime'])
    upstream.inputs = [Input(i['hash'][::-1].hex(), i['index'], i['sequence'], i['script'], witness)
                       for i, witness in zip(tx['inputs'], tx['witnesses'])]
    upstream.outputs = [(v if v < 1 << 63 else v - (1 << 64), script) for v, script in tx['outputs']]
    assert upstream.serialize() == raw
    counts['upstream_serialization'] += 1
    add_raw(raw)
    for tail in (b'\x00', b'\x01\x02', raw[:7]):
        add_raw(raw + tail)
    for cut in sorted({0, 1, 3, 4, 5, 6, 7, 39, len(raw) // 2, len(raw) - 4, len(raw) - 1}):
        add_raw(raw[:cut])

simple = {'version': 2, 'inputs': [{'hash': bytes(range(32)), 'index': 7, 'script': b'', 'sequence': 4}],
          'outputs': [(5, b'\x51')], 'witnesses': [[]], 'locktime': 6, 'has_witness': False}
raw = serialize(simple)
for index, width in ((4, 1), (41, 1), (46, 1), (55, 1)):
    value = raw[index]
    assert value < 253
    for marker, size in ((253, 2), (254, 4), (255, 8)):
        add_raw(raw[:index] + bytes([marker]) + value.to_bytes(size, 'little') + raw[index + width:])
for flag in (0, 2, 3, 127, 255):
    add_raw(raw[:4] + bytes([0, flag]) + raw[4:])
superfluous = dict(simple, has_witness=True)
add_raw(serialize(superfluous))
for width, marker in ((2, 253), (4, 254), (8, 255)):
    add_raw(raw[:4] + bytes([marker]) + bytes([255]) * width + raw[5:])
for size in range(len(raw)):
    add_raw(raw[:size])


def coin_argument(coin):
    hash_bytes, index, amount, script = coin
    return f'{hash_bytes.hex()}:{index}:{amount}:{hex_text(script)}'


def add_prepare(tx, index, coins, missing=False):
    raw = serialize(tx)
    result = 'none'
    if index < len(tx['inputs']):
        inp = tx['inputs'][index]
        found = next((c for c in coins if c[0] == inp['hash'] and c[1] == inp['index']), None)
        if found is not None:
            outpoint = inp['hash'] + inp['index'].to_bytes(4, 'little')
            result = f'{index}|{found[2]}|{outpoint.hex()}|{inp["sequence"]}|{hex_text(inp["script"])}|{hex_text(found[3])}|{witness_text(tx["witnesses"][index])}'
    if missing:
        assert result == 'none'
    requests.append(f'prepare {raw.hex()} {index} {",".join(map(coin_argument, coins)) or "-"}')
    expected.append(result)
    counts['prepared' if result != 'none' else 'prepare_rejection'] += 1


for tx in fixtures[:24]:
    coins = [(i['hash'], i['index'], 10000 + j, bytes([0, 32]) + bytes([j]) * 32)
             for j, i in enumerate(tx['inputs'])]
    # Irrelevant first entry and reverse lookup order must not affect matching.
    coins = [(b'\xff' * 32, 5, 99, b'\x51')] + coins[::-1]
    for index, inp in enumerate(tx['inputs']):
        add_prepare(tx, index, coins)
        add_prepare(tx, index, [], missing=True)
        wrong = [(inp['hash'], inp['index'] ^ 1, 100, b'\x51'),
                 (bytes([inp['hash'][0] ^ 1]) + inp['hash'][1:], inp['index'], 101, b'\x51')]
        add_prepare(tx, index, wrong, missing=True)
    add_prepare(tx, len(tx['inputs']), coins, missing=True)
    add_prepare(tx, 1 << 32, coins, missing=True)

# Equal outpoints at distinct input positions must retain distinct witnesses
# and sequences. This is structural decoding, not consensus duplicate-input validation.
duplicate = dict(fixtures[1])
duplicate['inputs'] = [dict(simple['inputs'][0], sequence=11), dict(simple['inputs'][0], sequence=22)]
duplicate['witnesses'], duplicate['has_witness'] = [[b'a', b''], [b'b', b'c']], True
for index in (0, 1):
    add_prepare(duplicate, index, [(bytes(range(32)), 7, 123, b'\x51')])


def double_sha(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()


def digest(tx, index, script_code, amount, mode):
    """Independent BIP143 construction; Lean now computes its own hashes."""
    def outpoint(item):
        return bytes.fromhex(item.txid)[::-1] + item.vout.to_bytes(4, 'little')

    def output(item):
        value, script = item
        return value.to_bytes(8, 'little') + script_bytes(script)

    base, anyone = mode & 31, bool(mode & 128)
    previous = bytes(32) if anyone else double_sha(b''.join(map(outpoint, tx.inputs)))
    sequences = bytes(32) if anyone or base in (2, 3) else double_sha(
        b''.join(item.sequence.to_bytes(4, 'little') for item in tx.inputs))
    outputs = bytes(32) if base == 2 or base == 3 and index >= len(tx.outputs) else double_sha(
        output(tx.outputs[index]) if base == 3 else b''.join(map(output, tx.outputs)))
    current = tx.inputs[index]
    preimage = ((tx.version & 0xffffffff).to_bytes(4, 'little') + previous + sequences + outpoint(current)
                + script_bytes(script_code) + amount.to_bytes(8, 'little')
                + current.sequence.to_bytes(4, 'little') + outputs + tx.locktime.to_bytes(4, 'little')
                + mode.to_bytes(4, 'little'))
    return int.from_bytes(double_sha(preimage), 'big')


def spend_fixture(outputs=3):
    tx = Tx(2, 499_999_999)
    tx.inputs = [Input(f'{i + 17:064x}', i + 3, 0x80000100 + i) for i in range(3)]
    tx.outputs = [(90_001 + i, bytes([0x51 + i]) + bytes([i]) * (2 + 19 * i)) for i in range(outputs)]
    return tx


def sign_spend(tx, index, script, script_code, amount, mode):
    signature = ecc.der(*ecc.sign(11, digest(tx, index, script_code, amount, mode)), mode)
    tx.inputs[index].witness = [signature, script]
    return signature


def add_native(tx, index, amount, locking_script, want, category):
    raw = tx.serialize()
    coins = [(bytes.fromhex(item.txid)[::-1], item.vout, amount, locking_script) for item in tx.inputs]
    requests.append(f'native {raw.hex()} {index} {",".join(map(coin_argument, coins))}')
    expected.append(str(want).lower())
    native_requests.append(f'{locking_script.hex()} {amount} {raw.hex()} {index}')
    native_expected.append('1' if want else '0')
    spend_categories[category] = spend_categories.get(category, 0) + 1


public = ecc.compress(ecc.mul(11))
script = push(public) + b'\xac'
locking_script = b'\x00\x20' + hashlib.sha256(script).digest()
for mode in range(256):
    tx = spend_fixture()
    signature = sign_spend(tx, 1, script, script, 100_000, mode)
    add_native(tx, 1, 100_000, locking_script, True, 'all_hash_types')
    # Every mode still binds the current input amount.
    add_native(tx, 1, 100_001, locking_script, False, 'wrong_amount')
    bad = deepcopy(tx)
    value, output_script = bad.outputs[1]
    bad.outputs[1] = (value + 1, output_script)
    add_native(bad, 1, 100_000, locking_script, mode & 31 == 2, 'output_mutation')

tx = spend_fixture()
signature = sign_spend(tx, 1, script, script, 100_000, 1)
for index in (0, 2, 3, 1 << 32):
    # The native wrapper's input index is u32; use its largest valid value.
    index = min(index, (1 << 32) - 1)
    add_native(tx, index, 100_000, locking_script, False, 'wrong_index')
bad = deepcopy(tx)
bad.inputs[1].script_sig = b'\x00'
add_native(bad, 1, 100_000, locking_script, False, 'nonempty_script_sig')
add_native(tx, 1, 100_000, locking_script[:-1] + bytes([locking_script[-1] ^ 1]), False, 'wrong_script_hash')
bad = deepcopy(tx)
bad.inputs[1].witness = []
add_native(bad, 1, 100_000, locking_script, False, 'missing_witness')
bad = deepcopy(tx)
bad.inputs[1].witness = [script, signature]
add_native(bad, 1, 100_000, locking_script, False, 'wire_order')
bad = deepcopy(tx)
bad.inputs[1].witness = [bytes(521), signature, script]
add_native(bad, 1, 100_000, locking_script, False, 'oversized_item')
bad = deepcopy(tx)
bad.inputs[1].witness = [b'', signature, script]
add_native(bad, 1, 100_000, locking_script, False, 'unclean_stack')

for mode in (1, 2, 3, 0x81, 0x82, 0x83, 0, 0xff):
    for outputs in (0, 1):
        tx = spend_fixture(outputs)
        sign_spend(tx, 2, script, script, 100_002, mode)
        add_native(tx, 2, 100_002, locking_script, True, 'missing_single_output')
    # OP_2DROP belongs to the verified PQSB subset; the two pushed 0xab
    # bytes must not be mistaken for executed separators.
    for code, suffix in ((b'\xab' + script, script),
                         (b'\x01\xab\x01\xab\x6d\xab' + script + b'\xab', script + b'\xab')):
        tx = spend_fixture()
        sign_spend(tx, 1, code, suffix, 100_000, mode)
        spk = b'\x00\x20' + hashlib.sha256(code).digest()
        add_native(tx, 1, 100_000, spk, True, 'code_separator')


NATIVE_SOURCE = r'''
#include <iostream>
#include <string>
#include <vector>
#include <bitcoinconsensus.h>
static int nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}
int main() {
    std::string line;
    while (std::getline(std::cin, line)) {
        if (line == "-") line.clear();
        if (line.size() % 2) return 2;
        std::vector<unsigned char> tx(line.size() / 2);
        for (size_t i = 0; i < tx.size(); ++i) {
            int high = nibble(line[2*i]), low = nibble(line[2*i+1]);
            if (high < 0 || low < 0) return 3;
            tx[i] = static_cast<unsigned char>(16*high + low);
        }
        unsigned char script[] = {0x51};
        bitcoinconsensus_error error;
        (void)bitcoinconsensus_verify_script_with_amount(script, 1, 0, tx.data(), tx.size(), 0, 0, &error);
        // ERR_OK is set after deserialization, index, and exact-size checks,
        // regardless of the later script verification Boolean result.
        std::cout << static_cast<int>(error) << '\n';
    }
}
'''

progress = ROOT / 'artifacts/p7-transaction-runner-progress.log'
progress.parent.mkdir(exist_ok=True)
# Native compilation preserves the Lean implementation while avoiding the
# interpreter overhead of hundreds of reference affine-curve verifications.
build_log = ROOT / 'artifacts/p7-transaction-native-build.log'
with build_log.open('w') as diagnostics:
    proc = subprocess.run(['lake', 'build', 'TransactionRunner'], cwd=ROOT / 'lean',
                          stdout=diagnostics, stderr=subprocess.STDOUT, timeout=900)
assert proc.returncode == 0, {'exit': proc.returncode, 'build_tail': build_log.read_text()[-2000:]}
runner = ROOT / 'lean/.lake/build/bin/TransactionRunner'
with progress.open('w') as diagnostics:
    proc = subprocess.run([str(runner)], input='\n'.join(requests) + '\n', text=True,
                          stdout=subprocess.PIPE, stderr=diagnostics, timeout=1800)
assert proc.returncode == 0, {'exit': proc.returncode, 'stdout_prefix': proc.stdout[:600],
                                'stdout_lines': len(proc.stdout.splitlines()), 'stderr_tail': progress.read_text()[-2000:]}
actual = proc.stdout.splitlines()
assert len(actual) == len(expected), (len(actual), len(expected), proc.stderr)
failures = [(i, requests[i][:80], want[:160], got[:160]) for i, (want, got) in
            enumerate(zip(expected, actual)) if want != got]

archives = sorted((APP / 'verifier/target/release/build').rglob('libbitcoinconsensus.a'))
assert len(archives) == 1, 'Build exactly one pinned release consensus verifier.'
secp = archives[0].with_name('libsecp256k1.a')
cargo_home = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo'))
headers = sorted((cargo_home / 'registry/src').glob(
    '*/bitcoinconsensus-0.106.0+26.0/depend/bitcoin/src/script/bitcoinconsensus.h'))
assert len(headers) == 1
with tempfile.TemporaryDirectory(prefix='pqsb-transaction-oracle-') as directory:
    directory = Path(directory)
    source, binary = directory / 'oracle.cpp', directory / 'oracle'
    source.write_text(NATIVE_SOURCE)
    # Match Rust's normal dead-code elimination: the archive also contains
    # unused EllSwift methods whose optional secp module is not linked here.
    dead_code = ['-Wl,-dead_strip'] if sys.platform == 'darwin' else ['-Wl,--gc-sections']
    proc = subprocess.run(shlex.split(os.environ.get('CXX', 'c++')) +
                          ['-std=c++17', '-O2', '-I', str(headers[0].parent), str(source),
                           str(archives[0]), str(secp)] + dead_code + ['-o', str(binary)],
                          text=True, capture_output=True, timeout=90)
    assert proc.returncode == 0, {'exit': proc.returncode, 'stdout_prefix': proc.stdout[:600],
                                'stdout_lines': len(proc.stdout.splitlines()), 'stderr_tail': proc.stderr[-2000:]}
    proc = subprocess.run([str(binary)], input='\n'.join(raw_cases) + '\n',
                          text=True, capture_output=True, timeout=120)
    assert proc.returncode == 0, {'exit': proc.returncode, 'stdout_prefix': proc.stdout[:600],
                                'stdout_lines': len(proc.stdout.splitlines()), 'stderr_tail': proc.stderr[-2000:]}
core_codes = [int(value) for value in proc.stdout.splitlines()]
assert len(core_codes) == len(raw_expected)
core_failures = [(i, want, code) for i, (want, code) in enumerate(zip(raw_expected, core_codes)) if want != (code == 0)]
verifier = APP / 'verifier/target/release/qsb_verify'
proc = subprocess.run([str(verifier)], input='\n'.join(native_requests) + '\n', text=True,
                      capture_output=True, timeout=180)
assert proc.returncode == 0, {'exit': proc.returncode, 'stderr': proc.stderr[-2000:]}
native_actual = proc.stdout.splitlines()
assert len(native_actual) == len(native_expected)
native_failures = [(i, want, got) for i, (want, got) in enumerate(zip(native_expected, native_actual)) if want != got]
print(json.dumps({'counts': counts, 'lean_requests': len(requests), 'core_parser_requests': len(raw_cases),
                  'lean_execution': 'Lake-compiled TransactionRunner executable',
                  'concrete_spend_categories': spend_categories, 'core_spend_requests': len(native_requests),
                  'mismatches': len(failures) + len(core_failures) + len(native_failures), 'failures': failures[:10],
                  'core_failures': core_failures[:10],
                  'core_spend_failures': native_failures[:10],
                  'core_oracle': 'Dedicated deserialize/index/size error code; script result is ignored; flags=0',
                  'scope': 'Exact wire fields and UTXO association plus concrete SHA256/BIP143/secp256k1/P2WSH individual spends; finite Core evidence, not universal refinement or full PQSB witnesses'}, indent=2))
raise SystemExit(bool(failures or core_failures or native_failures))
