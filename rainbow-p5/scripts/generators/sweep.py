"""Split all 766480 sorted tuples into modest kernel jobs, then join proofs."""
from pathlib import Path

root = Path("Generated")
root.mkdir(exist_ok=True)
header = """namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384
"""
pieces = []
current = []
count = 0
for d in reversed(range(64)):
    for c in reversed(range(d+1)):
        size = (c+1)*(c+2)//2
        if count + size > 4500:
            pieces.append(current)
            current = []
            count = 0
        current.append((d,c))
        count += size
pieces.append(current)
imports = []
for j, pairs in enumerate(pieces):
    name = f"Part{j:03}"
    imports.append(f"import Generated.{name}")
    with (root / f"{name}.lean").open("w") as out:
        print("import Sweep",file=out)
        print(header,file=out)
        for d,c in pairs:
            print(f"theorem test_{d}_{c} : slice {d} {c} = true := by decide +kernel", file=out)
        print("end RainbowP5.Sweep",file=out)

def chain(names):
    term = "rfl"
    for i,name in enumerate(names):
        term = f"step (n := {i}) {name} ({term})"
    return term

with (root / "Complete.lean").open("w") as out:
    print(*imports, sep="\n", file=out)
    print(header,file=out)
    for d in range(64):
        term = chain(f"test_{d}_{c}" for c in range(d+1))
        print(f"theorem col{d} : loop {d+1} (slice {d}) = true :=\n  {term}",file=out)
    term = chain(f"col{d}" for d in range(64))
    print(f"theorem complete : loop 64 (fun d => loop (d+1) (slice d)) = true :=\n  {term}",file=out)
    print("#print axioms complete\nend RainbowP5.Sweep",file=out)

for b in range(16):
    with (root / f"Row{b:02}.lean").open("w") as out:
        print("import Row",file=out)
        print(header,file=out)
        for j in range(4*b,4*b+4):
            print(f"theorem sym{j} : symRow {j} = true := by decide +kernel", file=out)
        print("end RainbowP5.Sweep",file=out)
with (root / "Sym.lean").open("w") as out:
    for b in range(16):
        print(f"import Generated.Row{b:02}",file=out)
    print(header,file=out)
    term = chain(f"sym{j}" for j in range(64))
    print(f"theorem checked : loop 64 symRow = true :=\n  {term}",file=out)
    print("#print axioms checked\nend RainbowP5.Sweep",file=out)
