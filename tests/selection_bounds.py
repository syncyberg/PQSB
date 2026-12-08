"""Check the upstream numeric-read bug and our patch against Bitcoin Core."""
import argparse
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts/p0'))
from implementation import patched_app
from layout import APP, check_upstream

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

def run(app, baseline):
    sys.path.insert(0, str(app))
    from qsb2 import check, model
    from qsb2.script import OP_1, OP_2DROP, OP_DROP, OP_PICK, OP_ROLL
    from qsb2.tx import Input, Tx

    # The native verifier is built once from the unchanged, pinned submodule.
    check.VERIFIER = str(APP / 'verifier/target/release' / Path(check.VERIFIER).name)
    if not Path(check.VERIFIER).is_file():
        raise SystemExit('Build upstream/PQSB/pqai-btc-everything/implementation-app/verifier first.')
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
            expected_python = (True if baseline and name in {'five-byte zero', 'five-byte negative zero', 'twenty-byte operand'} else expected)
            results.append({'opcode': 'ROLL' if op == OP_ROLL else 'PICK', 'case': name,
                            'expected': expected, 'expected_python': expected_python, 'python': python_ok, 'core': core_ok, 'reason': reason})
    print(json.dumps({'variant': 'upstream' if baseline else 'patched',
                      'cases': results,
                      'mismatches': sum(r['python'] != r['core'] for r in results)}, indent=2))
    return any(r['python'] != r['expected_python'] or r['core'] != r['expected'] for r in results)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline', action='store_true', help='Verify the six known upstream mismatches')
    args = parser.parse_args()
    check_upstream()
    with nullcontext(APP) if args.baseline else patched_app() as app:
        failed = run(app, args.baseline)
    raise SystemExit(failed)
