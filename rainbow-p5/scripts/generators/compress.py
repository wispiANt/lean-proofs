"""Generate a retraction witness. Compression.lean checks it independently."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from verify import allowed, types

V = types()
raw = [(frozenset(i for i in range(4) if x >> i & 1), x >> 4) for x in range(128)]
stay = list(range(128))
rows = [sum(1 << (4*j+c) for j,u in enumerate(raw) for c in range(4)
            if allowed(v,u,c)) for v in raw]
mask = (1 << 512)-1
target = list(stay)
while len(stay)>64:
    i,j = next((i,j) for i in stay if raw[i] not in V for j in stay
               if i != j and not (rows[i] & mask & ~rows[j]))
    stay.remove(i)
    mask ^= 15 << (4*i)
    target = [j if k == i else k for k in target]
print(hex(sum(V.index(raw[k]) << (6*i) for i,k in enumerate(target))))
