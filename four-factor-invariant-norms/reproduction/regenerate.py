"""Rebuild the checked-in witnesses from the bundled integer inputs."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
(root / '.lake').mkdir(exist_ok=True)
for script in ('generate_grams', 'generate_tables', 'bases', 'cert_data', 'cert_identity'):
    subprocess.run([sys.executable, '-B', f'reproduction/{script}.py'], cwd=root, check=True)
