module

public import Four.CertSharp

@[expose] public section

namespace UI4.Small.Cert

/-- Data rows are packed least significant entry first. This is only an input
format; the soundness proofs apply to any decoded data. -/
def unpack (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => x%base :: unpack base n (x/base)

def unpackRow (x : ℕ × ℕ) : List ℤ :=
  (unpack 1000000000 x.1 x.2).map fun t => (t:ℤ)-500000000

def unpackTerm (x : ℕ) : ℤ × Word :=
  let c := (x/1225:ℕ)
  let w := x%1225
  ((c:ℤ)-2, if w = 0 then [] else if w ≤ 32 then [w-1] else [(w-33)/32, (w-33)%32])

def unpackBasis (x : ℕ × ℕ) : Poly := (unpack 10000 x.1 x.2).map unpackTerm

def packed (l r : Local) (basis g : List (ℕ × ℕ)) : Block :=
  ⟨l,r,basis.map unpackBasis,g.map unpackRow⟩

end UI4.Small.Cert
