"""Regenerate the embedded integer tables for the six UI4 kernel checks."""
import json
from pathlib import Path
from textwrap import wrap

here = Path(__file__).resolve().parent
target = here.parent / "UI4" / "Certificates.lean"
source = target.read_text()
tables = []
for name, file in [("derivData", "four-ui"), ("sandData", "four-sandwich")]:
    data = json.loads((here / f"{file}.json").read_text())
    entries = [f"  ({row}, {den})" for den, row in data]
    body = ",\n".join("\n".join(wrap(entry, width=96, subsequent_indent="    ",
                                   break_on_hyphens=False)) for entry in entries)
    tables.append(f"def {name} : List (List Int × Int) := [\n{body}]\n\n")
target.write_text(source[:source.index("def derivData")] + "".join(tables)
                  + source[source.index("set_option maxRecDepth"):])
