module

public import Grid

@[expose] public section

namespace TwoColours.Reduced.Fr

/-! Decode two bits per node, least significant first. Reconstruct
midpoint coordinates from the two dyadic indices. Soundness of the
price check does not require any property of this decoder. If truncated,
the resulting tree must still pass every leaf test. -/
def decode (l : Fr) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Tree × ℕ
  | 0, code, _, _, _, _ => (.leaf, code)
  | depth+1, code, i, m, j, n =>
    let rest := code / 4
    if code % 4 = 0 then (.leaf,rest)
    else if code % 4 = 1 then (.base,rest)
    else if code % 4 = 2 then
      let a := decode l depth rest (2*i) (2*m) j n
      let b := decode l depth a.2 (2*i+1) (2*m) j n
      (.s (frac (2*i+1) (2*m)) a.1 b.1,b.2)
    else
      let a := decode l depth rest i m (2*j) (2*n)
      let b := decode l depth a.2 i m (2*j+1) (2*n)
      (.t ((frac (2*j+1) (2*n)).div l) a.1 b.1,b.2)

def unpack (l : Fr) (code : ℕ) : Tree :=
  (decode l 64 code 0 1 0 1).1

end TwoColours.Reduced.Fr
