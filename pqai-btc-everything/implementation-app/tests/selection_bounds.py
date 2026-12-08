"""Consensus differential tests for numeric reads used by the selection proof."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from qsb2 import check, model
from qsb2.script import OP_1, OP_2DROP, OP_DROP, OP_PICK, OP_ROLL
from qsb2.tx import Input, Tx

if not Path(check.VERIFIER).is_file():
    raise SystemExit('Build verifier/ with cargo build --release --locked before this test.')

cases = [
    ('empty zero', b'', True),
    ('zero', b'\x00', True),
    ('negative zero', b'\x80', True),
    ('four-byte zero', b'\x00' * 4, True),
    ('four-byte negative zero', b'\x00' * 3 + b'\x80', True),
    ('five-byte zero', b'\x00' * 5, False),
    ('five-byte negative zero', b'\x00' * 4 + b'\x80', False),
    ('negative one', b'\x81', False),
    ('out of range', b'\x01', False),
    ('maximum four-byte positive', b'\xff\xff\xff\x7f', False),
    ('twenty-byte operand', b'\x00' * 20, False),
]
results = []
for op in (OP_ROLL, OP_PICK):
    script = bytes([op, OP_DROP if op == OP_ROLL else OP_2DROP, OP_1])
    for name, argument, expected in cases:
        witness = [b'payload', argument]
        tx = Tx(2, 0)
        tx.inputs.append(Input('11' * 32, 0, 0xfffffffd, witness=witness + [script]))
        tx.outputs.append((99_000, b'\x00\x14' + bytes(20)))
        python_ok, reason, _ = model.run(script, witness, tx, 0, 100_000, legacy=False)
        core_ok = check.consensus_output(tx.serialize().hex(), b'\x00\x20' + hashlib.sha256(script).digest(), 100_000)
        results.append({'opcode': 'ROLL' if op == OP_ROLL else 'PICK', 'case': name,
                        'expected': expected, 'python': python_ok, 'core': core_ok, 'reason': reason})
print(json.dumps(results, indent=2))
failed = [r for r in results if r['python'] != r['expected'] or r['core'] != r['expected']]
raise SystemExit(bool(failed))
