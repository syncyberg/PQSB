"""Tests that a lock is spent once (qsb2/cli.py) and of the builder's guards around it (tools/pqsb_app.py).
python3 tests/once.py. Regtest locks at test limits and the Python search: no node, no network.

1. SegWit and Legacy: a spend is recorded in the lock's file before its own file appears; a second spend is refused, with
   the record or with only the spend file there (a lock file restored from a backup); a failure at the record leaves no
   spend to give out; a stop after it is repaired by the next run; two spends started together give one.
2. SegWit: the coin is checked in Python before the search (the outpoint, the amount, the funding transaction).
3. The builder: no second spend and no second funding of one deposit; a fee that looks like a slip and a funding not
   known to be mined are asked about first; no change of vault while a step runs.
"""
import json, os, shutil, subprocess, sys, tempfile
from unittest.mock import patch
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, R); sys.path.insert(0, os.path.join(R, 'tools'))
from qsb2 import tx as txm
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
q = lambda *a: subprocess.run([sys.executable, '-m', 'qsb2'] + [str(x) for x in a], cwd=R, env=ENV, capture_output=True, text=True)
A1 = txm.segwit_address('regtest', 0, bytes([1]) * 20); A2 = txm.segwit_address('regtest', 0, bytes([2]) * 20)
bad = []
def test(name, ok, extra=''):
    print(('  ok   ' if ok else '  FAIL ') + name + (f'   [{extra}]' if extra else ''))
    if not ok: bad.append(name)
TMP = tempfile.mkdtemp(prefix='qsb2-once-')
def vault():
    d = tempfile.mkdtemp(prefix='once-', dir=TMP); L = os.path.join(d, 'LOCK.json')
    addr = q('p2wsh', 'new', L, '--network', 'regtest', '--test-limits', '--level', '64').stdout.split('fund once:')[1].strip()
    f = txm.Tx(2, 0); f.inputs.append(txm.Input('11' * 32, 0)); f.outputs.append((100_000, txm.script_of_address(addr, 'regtest')))
    F = os.path.join(d, 'FUND.hex'); open(F, 'w').write(f.serialize().hex() + '\n')
    return d, L, F, f.txid()
def spend(L, fid, to, fee, *more): return q('p2wsh', 'spend', L, '--outpoint', f'{fid}:0', '--amount', 100000, '--to', to, '--fee', fee, '--python', *more)
last = lambda r: (r.stderr.strip().splitlines() or [''])[-1][:110]

print('SegWit')
d, L, F, fid = vault(); H = os.path.join(d, 'LOCK.spend.hex')
r = spend(L, fid, A1, 2000, '--funding', F)
test('a spend is written, recorded in the lock file, with no leftovers', r.returncode == 0 and json.load(open(L))['spent_by'] == txm.parse_tx(bytes.fromhex(open(H).read().strip())).txid()
     and sorted(os.listdir(d)) == ['FUND.hex', 'LOCK.json', 'LOCK.json.signing.lock', 'LOCK.spend.hex'], ' '.join(sorted(os.listdir(d))))
raw = open(H).read()
r = spend(L, fid, A2, 5000); test('a second spend is refused, and the first stays', r.returncode != 0 and open(H).read() == raw, last(r))

d, L, F, fid = vault(); H = os.path.join(d, 'LOCK.spend.hex'); bak = L + '.bak'; shutil.copy(L, bak)
spend(L, fid, A1, 2000); raw = open(H).read(); shutil.copy(bak, L)
r = spend(L, fid, A2, 5000); test('the lock file restored from a backup made before the spend: refused, for the spend file is there', r.returncode != 0 and open(H).read() == raw and not json.load(open(L)).get('spent_by'), last(r))

d, L, F, fid = vault(); H = os.path.join(d, 'LOCK.spend.hex')
fail_write = "from qsb2 import cli; from unittest.mock import patch; patch.object(cli, '_write_secret', side_effect=OSError('injected record failure')).start(); cli.main()"
r = subprocess.run([sys.executable, '-c', fail_write, 'p2wsh', 'spend', L, '--outpoint', f'{fid}:0',
                    '--amount', '100000', '--to', A1, '--fee', '2000', '--python'], cwd=R, env=ENV, capture_output=True, text=True)
test('a failure at the record leaves no spend file to give out', 'injected record failure' in r.stderr and r.returncode != 0 and not os.path.exists(H) and not json.load(open(L)).get('spent_by'))
r = spend(L, fid, A2, 5000); test('and the lock, not spent, can then be spent', r.returncode == 0 and os.path.exists(H) and not os.path.exists(H + '.new'))

d, L, F, fid = vault(); H = os.path.join(d, 'LOCK.spend.hex')
spend(L, fid, A1, 2000); raw = open(H).read(); os.unlink(H)          # stopped between the record and the file
r = spend(L, fid, A2, 5000); test('a stop between the record and the file: the next run restores the file and refuses', r.returncode != 0 and os.path.exists(H) and open(H).read() == raw, last(r))

d, L, F, fid = vault(); H = os.path.join(d, 'LOCK.spend.hex')
p1 = subprocess.Popen([sys.executable, '-m', 'qsb2', 'p2wsh', 'spend', L, '--outpoint', f'{fid}:0', '--amount', '100000', '--to', A1, '--fee', '2000', '--python'], cwd=R, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
p2 = subprocess.Popen([sys.executable, '-m', 'qsb2', 'p2wsh', 'spend', L, '--outpoint', f'{fid}:0', '--amount', '100000', '--to', A2, '--fee', '5000', '--python'], cwd=R, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
(o1, e1), (o2, e2) = p1.communicate(), p2.communicate()
test('two spends started together: one is written, the other refused', sorted([p1.returncode, p2.returncode]) == [0, 1] and any(msg in e1 + e2 for msg in ('cannot reserve', 'already has a spend')) and json.load(open(L))['spent_by'] == txm.parse_tx(bytes.fromhex(open(H).read())).txid(), (e1 + e2).strip().splitlines()[-1][:90])

d, L, F, fid = vault(); H = os.path.join(d, 'LOCK.spend.hex')
os.mkdir(L + '.jobs')
stale = os.path.join(L + '.jobs', 'old.qsbjob')
unrelated = os.path.join(d, 'other.qsbjob')
for name in (stale, unrelated):
    with open(name, 'w') as stream: stream.write('test job')
r = spend(L, fid, A1, 2000)
test('a retry clears the interrupted job for this lock only', r.returncode == 0 and not os.path.exists(stale) and os.path.isfile(unrelated))

print('SegWit: the coin is checked before the search')
d, L, F, fid = vault(); H = os.path.join(d, 'LOCK.spend.hex')
cases = [('an amount that is not the output\'s', ['--outpoint', f'{fid}:0', '--amount', 1000000, '--fee', 2000]),
         ('a txid cut short', ['--outpoint', f'{fid[:62]}:0', '--amount', 100000, '--fee', 2000]),
         ('another transaction\'s outpoint', ['--outpoint', '22' * 32 + ':0', '--amount', 100000, '--fee', 2000]),
         ('another output of it', ['--outpoint', f'{fid}:1', '--amount', 100000, '--fee', 2000]),
         ('a fee below 0', ['--outpoint', f'{fid}:0', '--amount', 100000, '--fee', -50000])]
for name, args in cases:
    r = q('p2wsh', 'spend', L, *args, '--to', A1, '--python', '--funding', F, '--low-fee')
    test(f'{name}: refused, nothing written, the lock not spent', r.returncode != 0 and not os.path.exists(H) and not json.load(open(L)).get('spent_by'), last(r))
r = spend(L, fid, A1, 2000, '--funding', F); test('and the right coin is then spent', r.returncode == 0)

print('Legacy')
d = tempfile.mkdtemp(prefix='once-', dir=TMP); L = os.path.join(d, 'LOCK.json'); H = os.path.join(d, 'LOCK.spend.hex'); F = os.path.join(d, 'FUND.hex')
r = q('legacy', 'new', L, '--level', '124', '--D', '59', '--network', 'regtest'); assert r.returncode == 0, r.stderr
from qsb2 import legacy_four
script = legacy_four.from_json(json.load(open(L))).script
f = txm.Tx(2, 0); f.inputs.append(txm.Input('11' * 32, 0)); f.outputs.append((100_000, script)); open(F, 'w').write(f.serialize().hex() + '\n')
bak = L + '.bak'; shutil.copy(L, bak)
duplicate = os.path.join(d, 'duplicate.hex')
f.outputs.append((22_000, script))
with open(duplicate, 'w') as stream: stream.write(f.serialize().hex())
r = q('legacy', 'spend', L, '--funding', duplicate, '--to', A1, '--fee', 3000, '--python')
test('two matching funding outputs are refused before the signing record or spend is written',
     r.returncode != 0 and 'more than once' in r.stderr and not json.load(open(L)).get('spent_by') and not os.path.exists(H))
test('and the refusal names them, their amounts and --output',
     'output 0 with 100,000 sats, output 1 with 22,000 sats' in r.stderr and '--output N (the largest is output 0)' in r.stderr, last(r))
r = q('legacy', 'spend', L, '--funding', duplicate, '--to', A1, '--fee', 3000, '--python', '--output', 2)
test('--output of an output that does not pay the lock: refused, nothing written',
     r.returncode != 0 and 'not an output' in r.stderr and not json.load(open(L)).get('spent_by') and not os.path.exists(H), last(r))
r = q('legacy', 'spend', L, '--funding', F, '--to', A1, '--fee', 3000, '--python', '--output', 1)
test('nor for a funding of one output, --output of another', r.returncode != 0 and 'not an output' in r.stderr and not os.path.exists(H), last(r))
d2 = tempfile.mkdtemp(prefix='once-', dir=TMP); L2 = os.path.join(d2, 'LOCK.json'); H2 = os.path.join(d2, 'LOCK.spend.hex'); F2 = os.path.join(d2, 'FUND.hex')
r = q('legacy', 'new', L2, '--level', '124', '--D', '59', '--network', 'regtest'); assert r.returncode == 0, r.stderr
f2 = txm.Tx(2, 0); f2.inputs.append(txm.Input('11' * 32, 0)); script2 = legacy_four.from_json(json.load(open(L2))).script
f2.outputs += [(100_000, script2), (22_000, script2)]; open(F2, 'w').write(f2.serialize().hex() + '\n')
r = q('legacy', 'spend', L2, '--funding', F2, '--to', A1, '--fee', 3000, '--python', '--output', 1)
t2 = txm.parse_tx(bytes.fromhex(open(H2).read().strip())) if os.path.exists(H2) else None
test('with --output 1 that output is spent, and the other is said to stay locked',
     r.returncode == 0 and t2 and (t2.inputs[0].txid, t2.inputs[0].vout) == (f2.txid(), 1) and t2.outputs[0][0] == 19_000
     and 'output 0 with 100,000 sats stays locked for good' in r.stderr, last(r))
r = q('legacy', 'spend', L2, '--funding', F2, '--to', A2, '--fee', 3000, '--python', '--output', 0)
test('and the other output is then refused: the lock has its spend', r.returncode != 0 and 'already has a spend' in r.stderr
     and txm.parse_tx(bytes.fromhex(open(H2).read().strip())).txid() == t2.txid(), last(r))
r = q('legacy', 'spend', L, '--funding', F, '--to', A1, '--fee', -5, '--python'); test('a fee below 0: refused', r.returncode != 0 and not os.path.exists(H), last(r))
r = q('legacy', 'spend', L, '--funding', F, '--to', A1, '--fee', 3000, '--python'); raw = open(H).read() if os.path.exists(H) else ''
test('a spend is written and recorded', r.returncode == 0 and json.load(open(L)).get('spent_by') == txm.parse_tx(bytes.fromhex(raw.strip())).txid(), last(r))
r = q('legacy', 'spend', L, '--funding', F, '--to', A2, '--fee', 4000, '--python'); test('a second spend is refused', r.returncode != 0 and open(H).read() == raw, last(r))
shutil.copy(bak, L); r = q('legacy', 'spend', L, '--funding', F, '--to', A2, '--fee', 4000, '--python')
test('with the lock file restored from a backup: refused, for the spend file is there', r.returncode != 0 and open(H).read() == raw, last(r))

print('The builder')
import pqsb_app as A
A.SETTINGS = ''
home = os.path.join(TMP, 'home'); folder = os.path.join(home, 'vault-01'); os.makedirs(folder)
A.STATE.update(home=home, folder=folder, network='main', mode='segwit', level='64')
# This fixture exercises the builder's fee and confirmation checks even on a host without a native verifier.
from qsb2 import p2wsh_pins
lock = p2wsh_pins.PinLock.level(64)
with open(A.path('lock'), 'w') as stream: json.dump(p2wsh_pins.to_json(lock, 'main'), stream)
addr = txm.p2wsh_address('main', lock.script)
A.write_file('kind', 'segwit 64 main'); A.write_file('address', addr)
f = txm.Tx(2, 0); f.inputs.append(txm.Input('11' * 32, 0)); f.outputs.append((10_000_000, txm.script_of_address(addr, 'main')))
A.api_lock_paid({'hex': f.serialize().hex()})
ran = []
A.run_job = lambda kind, args, env_extra=None, done=None: ran.append((kind, [str(a) for a in args])) and None
TO = txm.segwit_address('main', 0, bytes([1]) * 20)
def asked(body):
    try: A.api_spend(body); return None
    except A.Confirm as e: return e.key
    except ValueError as e: return f'refused: {e}'
test('mainnet, the funding not known to be mined: asked first, nothing run', asked({'to': TO, 'fee_rate': 2}) == 'unmined_ok' and not ran)
test('a fee of 300 sat/vB: asked first, nothing run', asked({'to': TO, 'fee_rate': 300, 'unmined_ok': True}) == 'high_fee_ok' and not ran)
test('a fee over half the coin counts as a slip too, and a usual fee does not', A.fee_slip(60_000, 60, 100_000) and not A.fee_slip(2_122, 2, 100_000))
test('once agreed, the spend runs with that fee', asked({'to': TO, 'fee_rate': 2, 'unmined_ok': True}) is None and len(ran) == 1 and ran[0][0] == 'spend')
with patch.object(A, 'tx_status', return_value={'state': 'mined'}):
    A.api_funding_status({})
ran.clear()
test('the funding known to be mined, a usual fee: the spend runs unasked', asked({'to': TO, 'fee_rate': 2}) is None and len(ran) == 1)
with patch.object(A, 'tx_status', return_value={'state': 'mempool'}):
    A.api_funding_status({})
ran.clear()
test('after a reorg the wallet asks again', asked({'to': TO, 'fee_rate': 2}) == 'unmined_ok' and not ran)
with patch.object(A, 'tx_status', return_value={'state': 'mined'}):
    A.api_funding_status({})
previous_txid = f.txid()
f.locktime += 1
A.api_lock_paid({'hex': f.serialize().hex()})
test('replacement funding in the same folder needs its own check', asked({'to': TO, 'fee_rate': 2}) == 'unmined_ok' and not ran)
test('a confirmation for the previous funding cannot sign its replacement',
     'funding transaction changed' in str(asked({'to': TO, 'fee_rate': 2, 'expected_funding': previous_txid, 'unmined_ok': True})) and not ran)
A.write_file('spend', '00'); ran.clear()
test('a vault whose spend is built: no second spend', str(asked({'to': TO, 'fee_rate': 2, 'unmined_ok': True})).startswith('refused') and not ran, asked({'to': TO, 'fee_rate': 2}))
os.remove(A.path('spend'))
A.JOB.update(running=True)
try: A.api_settings({'home': os.path.join(TMP, 'other'), 'network': 'main', 'mode': 'segwit', 'level': '64'}); moved = True
except ValueError: moved = False
test('no change of the vaults folder while a step runs', not moved and A.STATE['folder'] == folder)
try: A.api_settings({'network': 'main', 'mode': 'segwit', 'level': '64', 'hardware': 'auto'}); same = True
except ValueError: same = False
test('the page\'s own unchanged settings are still taken while a step runs', same)
A.JOB.update(running=False)

folder = os.path.join(home, 'vault-02'); os.makedirs(folder)
A.STATE.update(folder=folder, network='regtest', mode='legacy', level='124')
r = q('legacy', 'new', A.path('lock'), '--level', '124', '--D', '59', '--network', 'regtest'); assert r.returncode == 0, r.stderr
A.write_file('kind', 'legacy 124 regtest'); A.api_deposit({})
script = legacy_four.from_json(json.load(open(A.path('lock')))).script
two = txm.Tx(2, 0); two.inputs.append(txm.Input('11' * 32, 0)); two.outputs += [(30_000, script), (70_000, script)]
try: A.api_funding({'hex': two.serialize().hex()}); got = 'taken', ''
except A.Confirm as e: got = e.key, str(e)
test('a funding transaction that pays the lock twice is asked about first: one output is spent, the other given up',
     got[0] == 'one_output_ok' and 'output 0 with 30,000 sats, output 1 with 70,000 sats' in got[1]
     and 'output 1, the largest' in got[1] and 'give up the other 30,000 sats' in got[1] and not A.read_text('funding'), got[1][:60])
A.api_funding({'hex': two.serialize().hex(), 'one_output_ok': f'{two.txid()}:1'})
test('once agreed it is kept, and the spend takes the largest output', A.read_text('funding') == two.serialize().hex()
     and A.legacy_lock_out(A.read_text('funding')) == (two.txid(), 1))
ran.clear(); got = asked({'to': A1, 'fee_rate': 2, 'unmined_ok': True})
test('and the spend command is given that output', got is None and len(ran) == 1 and ran[0][1][-2:] == ['--outpoint', f'{two.txid()}:1'], str(got or ran[0][1][-4:]))
os.remove(A.path('funding')); ran.clear()
legacy_folder = folder; folder = os.path.join(home, 'vault-03'); os.makedirs(folder)                 # the same question for SegWit
A.STATE.update(folder=folder, mode='segwit', level='64')
lock3 = p2wsh_pins.PinLock.level(64); addr2 = txm.p2wsh_address('regtest', lock3.script)
with open(A.path('lock'), 'w') as stream: json.dump(p2wsh_pins.to_json(lock3, 'regtest'), stream)
A.write_file('kind', 'segwit 64 regtest'); A.write_file('address', addr2)
twice = txm.Tx(2, 0); twice.inputs.append(txm.Input('33' * 32, 0)); twice.outputs += [(5_000, b'\x51'), (40_000, txm.script_of_address(addr2, 'regtest')), (90_000, txm.script_of_address(addr2, 'regtest'))]
try: A.api_lock_paid({'hex': twice.serialize().hex()}); got = 'taken', '', None
except A.Confirm as e: got = e.key, str(e), e.value
test('SegWit: a payment that pays the address twice is asked about first, nothing kept',
     got[0] == 'one_output_ok' and 'give up the other 40,000 sats' in got[1] and not A.read_text('funding') and not A.read_text('outpoint'), got[1][:60])
try: A.api_lock_paid({'hex': twice.serialize().hex(), 'one_output_ok': True}); bare = 'taken'
except A.Confirm: bare = 'asked again'
test('a yes that does not name the output is no answer', bare == 'asked again' and not A.read_text('funding'))
got = A.api_lock_paid({'hex': twice.serialize().hex(), 'one_output_ok': got[2]})
test('once agreed, the largest output is the vault\'s coin', got == {'outpoint': f'{twice.txid()}:2', 'sats': 90_000}
     and A.read_text('outpoint') == f'{twice.txid()}:2 90000')
folder = legacy_folder; A.STATE.update(folder=folder, mode='legacy', level='124')
dep2 = txm.Tx(2, 0); dep2.inputs.append(txm.Input('44' * 32, 0)); dep2.outputs += [(60_000, txm.script_of_address(A.read_text('deposit'), 'regtest'))] * 2
try: A.api_deposit_paid({'hex': dep2.serialize().hex(), 'fee_rate': 2, 'one_output_ok': f'{dep2.txid()}:0'}); got = 'run'
except A.FieldError as e: got = str(e)
test('the deposit address paid twice is refused as before: that is an ordinary key, and nothing is given up', 'more than once' in got and not ran, got[:60])
pay = txm.Tx(2, 0); pay.inputs.append(txm.Input('22' * 32, 0)); pay.outputs.append((50_000_000, txm.script_of_address(A.read_text('deposit'), 'regtest')))
ran.clear()
try: A.api_deposit_paid({'hex': pay.serialize().hex(), 'fee_rate': 200}); got = 'run'
except A.Confirm as e: got = e.key
test('a funding fee of 200 sat/vB: asked first', got == 'high_fee_ok' and not ran)
A.api_deposit_paid({'hex': pay.serialize().hex(), 'fee_rate': 2})
test('a usual fee: the funding transaction is built', len(ran) == 1 and ran[0][0] == 'fundtx')
A.write_file('funding', '00')
try: A.api_deposit_paid({'hex': pay.serialize().hex(), 'fee_rate': 5}); got = 'run again'
except ValueError as e: got = str(e)
test('a vault with its funding transaction: no second one from the same payment, which would conflict', 'already' in got, got[:60])
try: A.api_fundtx({}); got = 'run again'
except ValueError as e: got = str(e)
test('the advanced funding builder also refuses to build again', 'already' in got and len(ran) == 1)
shutil.rmtree(TMP, ignore_errors=True)
print(f'\n{len(bad)} failed'); sys.exit(1 if bad else 0)
