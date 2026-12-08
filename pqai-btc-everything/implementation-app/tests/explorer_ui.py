"""Run: python3 tests/explorer_ui.py /path/to/chrome [browser flags]. No network fixtures."""
import json
import subprocess
import sys
import tempfile
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import pqsb_app as app

TX = '0123' + 'a' * 60
INDEX = dict(version=1, chain='regtest', updated=1, load_note='Documentation: <!-- example <script> example',
             entries=[dict(txid=TX, height=101, kind='funding', time=2**53-1, checks={'constructor': None})],
             mempool=[dict(kind='funding', txid='f' * 64)] + [
                 dict(kind='spend', txid=c * 64, funding=dict(txid=TX, vout=0)) for c in ('d', 'e')])
# Run in the document under test so the parent never needs access to a sandboxed DOM.
DRIVER = """<script>
function result(s) {
  if (parent === window) document.title = s;
  else parent.postMessage({result:s}, '*');
}
function checkPage() {
  try {
    if (!document.querySelector('.blk')) { setTimeout(checkPage, 20); return; }
    if (location.hash === '#mempool') {
      if (!document.querySelector('[data-b="mempool"][aria-current="true"]')) throw Error('mempool reload');
      result('ui-pass'); return;
    }
    const q = document.getElementById('q');
    q.value = '0123'; q.dispatchEvent(new Event('input'));
    q.dispatchEvent(new KeyboardEvent('keydown', {key:'Enter', bubbles:true}));
    if (document.querySelector('.txid').textContent !== '0123'+'a'.repeat(60)) throw Error('search');
    if (!document.getElementById('txd').textContent.includes('No checks ran')) throw Error('check verdict');
    document.querySelector('[data-b="mempool"]').click();
    if (location.hash !== '#mempool') throw Error('mempool fragment');
    result('ui-pass');
  } catch (e) { result('failed: '+e.message); }
}
checkPage();
</script>"""


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *_): pass

    def do_GET(self):
        path = self.path.split('?')[0]
        if path == '/index.json':
            body, kind = json.dumps(INDEX), 'application/json'
        elif path == '/public':
            body, kind = Path(app.EXPLORER_PAGE).read_text(encoding='utf8'), 'text/html'
        elif path == '/embedded':
            with patch.object(app, 'explorer_index', return_value=(json.dumps(INDEX).encode(), None)):
                body = app.explorer_page()
            kind = 'text/html'
        elif path in ('/frame', '/frame-refresh'):
            body = """<script>addEventListener('message', e => {
              if (e.source === document.querySelector('iframe').contentWindow && e.data.result)
                document.title = e.data.result;
            });</script><iframe sandbox="allow-scripts" src="/embedded"></iframe>"""
            if path == '/frame-refresh': body = body.replace('src="/embedded"', 'src="/embedded#mempool"')
            kind = 'text/html'
        else:
            self.send_error(404)
            return
        if path in ('/embedded', '/public'): body = body.replace('</body>', DRIVER + '</body>')
        self.send_response(200)
        self.send_header('Content-Type', kind + ';charset=utf-8')
        if path == '/embedded': self.send_header('Content-Security-Policy', app.EXPLORER_CSP)
        self.end_headers()
        self.wfile.write(body.encode())


if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    with ThreadingHTTPServer(('127.0.0.1', 0), Handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        try:
            for path in ('/public', '/public#mempool', '/frame', '/frame-refresh'):
                with tempfile.TemporaryDirectory() as profile:
                    cmd = [sys.argv[1], *sys.argv[2:], '--headless', '--disable-gpu', '--disable-background-networking',
                           '--user-data-dir=' + profile, '--virtual-time-budget=5000', '--dump-dom',
                           f'http://127.0.0.1:{server.server_port}{path}']
                    out = subprocess.run(cmd, capture_output=True, timeout=30, check=True)
                    if b'<title>ui-pass</title>' not in out.stdout:
                        raise AssertionError(f'{path}: browser did not complete the checks: {out.stdout[:350]!r}')
                    print(f'{path}: passed')
        finally:
            server.shutdown()
