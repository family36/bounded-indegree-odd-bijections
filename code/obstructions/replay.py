"""Replay from this directory, preserving the archived text and JSON."""
import json
from pathlib import Path
import subprocess
import sys

def main():
    folder = Path(__file__).resolve().parent
    for name in ('clock_lift','splice','cells','transfer','pump','check_periods','phase'):
        args = [sys.executable,'-B','-X','utf8']
        if name=='pump':
            # Run the identical generator with a private in-memory JSON sink.
            args += ['-c',"""import io, json, pump
from pathlib import Path
from contextlib import nullcontext
data=io.StringIO()
pump.open=lambda *a,**k: nullcontext(data)
pump.main()
assert json.loads(data.getvalue())==json.loads(Path('periods.json').read_text(encoding='utf8'))
"""]
        else:
            args.append(name+'.py')
        out = subprocess.check_output(args, cwd=folder, encoding='utf8')
        expected = (folder/(name+'.txt')).read_text(encoding='utf8')
        assert expected.splitlines()==out.splitlines(), name
        print(name,len(out.splitlines()),'lines OK',flush=True)
    print('All logs and period certificates reproduced.')

if __name__=='__main__':
    main()
