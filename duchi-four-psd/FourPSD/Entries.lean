module

public import FourPSD.PairDef

@[expose] public section

namespace Four.Cert
abbrev Idx := Fin 64
def flip (i : Idx) : Idx := i + 32
def key (k : ℕ) (i j : Idx) := 4096*k + 64*i.val + j.val
def code (k : ℕ) (i j : Idx) := key k (min i j) (max i j)
def e (k : ℕ) (i j : Idx) : Expr :=
  .atom (if k = 0 then min (code k i j) (code k (flip i) (flip j)) else code k i j)

def blk {ι : Type} (a b c : ι → ι → Expr) : Sum ι ι → Sum ι ι → Expr :=
  Sum.elim (fun i => Sum.elim (a i) (b i)) (fun j => Sum.elim (fun i => b i j) (c j))
end Four.Cert
