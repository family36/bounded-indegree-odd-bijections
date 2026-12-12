"""Recompute and compare stored outputs without rewriting any file."""
from pathlib import Path
import subprocess
import sys

def replay(stem):
    result = subprocess.run([sys.executable,'-B',stem+'.py'],capture_output=True,
                            text=True,check=True)
    data = Path(stem+'.txt').read_bytes()
    expected = data.decode('utf-16' if data.startswith(b'\xff\xfe') else 'utf-8-sig')
    assert result.stdout.splitlines()==expected.splitlines(), stem
    print(stem,'OK',flush=True)

if __name__=='__main__':
    for stem in ('six','audit','verify','verify_extend','gadget','rings','join','extend'):
        replay(stem)
