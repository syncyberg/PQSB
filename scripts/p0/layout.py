"""Shared paths and the immutable upstream boundary for P0 checks."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
UPSTREAM = ROOT / 'upstream/PQSB'
BASELINE = '3580b122962cca4089b92ae11cbd0ab1791682c5'
APP_PATH = Path('pqai-btc-everything/implementation-app')
APP = UPSTREAM / APP_PATH
PROJECTS = {
    'pqsb': UPSTREAM / 'pqsb-lean',
    'introspection': UPSTREAM / 'Paper/introspection-lean',
    'selection': ROOT / 'lean',
}


def check_upstream():
    """Fail before testing an uninitialized, modified, or unexpected dependency."""
    if not (UPSTREAM / '.git').exists():
        raise SystemExit('Initialize the dependency: git submodule update --init --recursive')
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=UPSTREAM, text=True).strip()
    if head != BASELINE:
        raise SystemExit(f'Expected upstream {BASELINE}, found {head}')
    dirty = subprocess.check_output(
        ['git', 'status', '--porcelain', '--untracked-files=normal'], cwd=UPSTREAM, text=True)
    if dirty:
        raise SystemExit('The upstream submodule must be clean; keep changes in the parent repository.')
    return head
