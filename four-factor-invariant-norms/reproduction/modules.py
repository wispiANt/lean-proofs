"""Format the generated proof modules for Lean's module system."""
from pathlib import Path


def write_module(path: Path, text: str) -> None:
    imports, body = text.split("\n\n", 1)
    lines = imports.splitlines()
    if not all(line.startswith("import ") for line in lines):
        raise ValueError(f"Expected an import block in {path}")
    header = "\n".join("public " + line for line in lines)
    path.write_text(f"module\n\n{header}\n\n@[expose] public section\n\n{body}")
