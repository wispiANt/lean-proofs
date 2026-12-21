#!/usr/bin/env python3
"""Check the axioms of every comparator target and every advertised supporting result.

Usage: python3 -I scripts/axiom-probe.py <proof-folder>  (after `lake build`; needs PyYAML)

Names come from comparator.json theorem_names and definition_names, and formalization.yaml
alignment.statements[].lean (text or list) and status.main_results[].declaration.
They are passed to scripts/AxiomProbe.lean as data, looked up exactly in the
environment of the solution module, and each must be a theorem or definition
declared in the package's own source and depend on no axiom outside
both comparator.json permitted_axioms and propext, Classical.choice, Quot.sound. Compare the observed union with
status.axioms and any per-result axiom lists.
"""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
from metadata_checks import axiom_errors  # noqa: E402

CEILING = {"propext", "Classical.choice", "Quot.sound"}
FOLDER = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*")
NAME = re.compile(r"[^.\s]+(?:\.[^.\s]+)*")


class ProbeError(Exception):
    pass


def name_list(value, where):
    values = value if isinstance(value, list) else [value]
    if not values or not all(isinstance(v, str) and NAME.fullmatch(v) and v.isprintable() for v in values):
        raise ProbeError(f"{where} must be a Lean name or a nonempty list of them, not {value!r}")
    return values


def expected_names(folder: Path):
    def unique(pairs):
        obj = {}
        for key, value in pairs:
            if key in obj:
                raise ProbeError(f"duplicate comparator key {key!r}")
            obj[key] = value
        return obj

    config = json.loads((folder / "comparator.json").read_text(encoding="utf-8"),
                        object_pairs_hook=unique)
    if not isinstance(config, dict) or not isinstance(config.get("theorem_names"), list):
        raise ProbeError("expected a comparator object with a theorem_names array")
    names = name_list(config["theorem_names"], "comparator.json theorem_names")
    definitions = config.get("definition_names", [])
    if not isinstance(definitions, list):
        raise ProbeError("expected a definition_names array")
    if definitions:
        names += name_list(definitions, "comparator.json definition_names")
    permitted = config.get("permitted_axioms")
    if not isinstance(permitted, list) or not all(isinstance(a, str) for a in permitted):
        raise ProbeError("expected permitted_axioms array of strings")
    modules = [config.get("solution_module"), config.get("challenge_module")]
    if not all(isinstance(m, str) and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", m)
               for m in modules) or modules[0] == modules[1]:
        raise ProbeError("expected distinct top-level solution and challenge modules")
    metadata = yaml.safe_load((folder / "formalization.yaml").read_text(encoding="utf-8"))
    if not isinstance(metadata, dict):
        raise ProbeError("expected metadata mapping")

    def entries(section, field):
        obj = metadata.get(section, {})
        if not isinstance(obj, dict) or not isinstance(obj.get(field, []), list):
            raise ProbeError(f"invalid {section}.{field}")
        return obj.get(field, [])

    statements = entries("alignment", "statements")
    results = entries("status", "main_results")
    if not statements and not results:
        raise ProbeError("missing advertised declarations")
    for index, entry in enumerate(statements):
        if not isinstance(entry, dict) or "lean" not in entry:
            raise ProbeError(f"alignment.statements[{index}] has no lean field")
        names += name_list(entry["lean"], f"alignment.statements[{index}].lean")
    for index, entry in enumerate(results):
        if not isinstance(entry, dict) or "declaration" not in entry:
            raise ProbeError(f"status.main_results[{index}] has no declaration")
        names += name_list(entry["declaration"], f"status.main_results[{index}].declaration")
    return sorted(set(names)), CEILING & set(permitted), modules, metadata.get("status", {})


def main() -> int:
    if len(sys.argv) != 2 or not FOLDER.fullmatch(sys.argv[1]):
        print("usage: axiom-probe.py <proof-folder>", file=sys.stderr)
        return 2
    folder = Path(__file__).resolve().parents[1] / sys.argv[1]
    if folder.is_symlink() or not folder.is_dir():
        print(f"error: {sys.argv[1]} is not a proof folder", file=sys.stderr)
        return 2
    try:
        names, allowed, (solution, challenge), status = expected_names(folder)
    except (OSError, ValueError, yaml.YAMLError, ProbeError) as error:
        print(f"error: {sys.argv[1]}: {error}", file=sys.stderr)
        return 1
    probe = Path(__file__).resolve().parent / "AxiomProbe.lean"
    with tempfile.TemporaryDirectory(prefix="axiom-probe.") as scratch:
        names_file, out_file = Path(scratch, "names.txt"), Path(scratch, "axioms.json")
        names_file.write_text("".join(n + "\n" for n in names), encoding="utf-8")
        run = subprocess.run(
            ["lake", "env", "lean", "--run", str(probe),
             solution, challenge, str(names_file), str(out_file)],
            cwd=folder,
        )
        if run.returncode != 0:
            print(f"error: Lean axiom probe exited with {run.returncode}", file=sys.stderr)
            return run.returncode
        found = json.loads(out_file.read_text(encoding="utf-8"))
    problems = []
    if sorted(found) != names:
        problems.append(f"probe reported {sorted(found)}, expected {names}")
    else:
        problems.extend(axiom_errors(status, found))
    for name in names:
        entry = found.get(name)
        if entry is None:
            continue
        axioms = entry["axioms"]
        print(f"{name} ({entry['kind']}): axioms {axioms}")
        if entry["kind"] == "axiom":
            problems.append(f"{name} is itself an axiom")
        if "sorryAx" in axioms:
            problems.append(f"{name} depends on sorry")
        extra = sorted(set(axioms) - allowed)
        if extra:
            problems.append(f"{name} uses axioms outside {sorted(allowed)}: {extra}")
    for problem in problems:
        print(f"error: {problem}", file=sys.stderr)
    return int(bool(problems))


if __name__ == "__main__":
    raise SystemExit(main())
