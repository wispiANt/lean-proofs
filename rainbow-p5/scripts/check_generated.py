"""Check the package against the bundled generators without altering the proof."""
from pathlib import Path
import io
import runpy
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
generators = root / 'generators'
lib = root.parent / 'RainbowP5'


def port(source):
    imports = []
    lines = source.splitlines()
    while lines and lines[0].startswith('import '):
        name = lines.pop(0).split()[1]
        imports.append('public import ' + (name if name == 'Std' else 'RainbowP5.' + name))
    body = [line for line in lines if not line.startswith('#print')]
    return '\n'.join(['module', '', *imports, '', '@[expose] public section', *body, ''])


def check(path, source):
    if path.read_text() != port(source):
        raise ValueError(f'generated source differs in {path}')


tables = io.StringIO()
runpy.run_path(str(generators / 'generate.py'))['write_tables'](tables)
check(lib / 'Tables.lean', tables.getvalue())
projection = subprocess.check_output(
    [sys.executable, '-B', str(generators / 'compress.py')], text=True
).strip()
if f'def projection : Nat := {projection}' not in (lib / 'Raw.lean').read_text().splitlines():
    raise ValueError('compression map differs')
with tempfile.TemporaryDirectory() as tmp:
    subprocess.run([sys.executable, str(generators / 'sweep.py')], cwd=tmp, check=True)
    generated = Path(tmp) / 'Generated'
    if {f.name for f in generated.glob('*.lean')} != {f.name for f in (lib / 'Generated').glob('*.lean')}:
        raise ValueError('different module list')
    for path in generated.glob('*.lean'):
        check(lib / 'Generated' / path.name, path.read_text())
    print('Matched the tables, projection and', len(list(generated.glob('*.lean'))), 'generated modules.')
