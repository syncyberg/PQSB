"""Apply our patch only in a temporary, ignored test workspace."""
from contextlib import contextmanager
import io
from pathlib import Path
import subprocess
import tarfile
import tempfile

from layout import APP_PATH, BASELINE, ROOT, UPSTREAM, check_upstream


@contextmanager
def patched_app():
    check_upstream()
    scratch = ROOT / 'artifacts/p0'
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='patched-implementation-', dir=scratch) as tmp:
        directory = Path(tmp)
        archive = subprocess.check_output(
            ['git', 'archive', BASELINE, str(APP_PATH / 'qsb2')], cwd=UPSTREAM)
        with tarfile.open(fileobj=io.BytesIO(archive)) as files:
            files.extractall(directory, filter='data')
        # A separate temporary Git directory prevents apply from finding the parent repo.
        subprocess.run(['git', 'init', '--quiet', str(directory)], check=True)
        patch = ROOT / 'patches/pick-roll-number-limit.patch'
        subprocess.run(['git', 'apply', '--check', str(patch)], cwd=directory, check=True)
        subprocess.run(['git', 'apply', str(patch)], cwd=directory, check=True)
        yield directory / APP_PATH
    check_upstream()
