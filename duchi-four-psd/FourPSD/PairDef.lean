module

public import FourPSD.Sparse

@[expose] public section

namespace Four.Cert

variable {ι : Type}

def offDiag (b : ι → ι → Expr) (i : ι) : List ℤ → List ι → Expr
  | t::r, j::xs => t • (b i j + b j i) + offDiag b i r xs
  | _, _ => 0

def pair (m : Tri) (b : ι → ι → Expr) (xs : List ι) : Expr :=
  match m, xs with
  | (t::r)::ss, i::ys => t • b i i + offDiag b i r ys + pair ss b ys
  | _, _ => 0

def diff (b : ι → ι → Expr) (a : ι) (i j : ι) : Expr :=
  b i j - b a j - b i a + b a a

end Four.Cert
