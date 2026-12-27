module

@[expose] public section

namespace Recht.Four
abbrev Ix := Fin 21
abbrev Table := List (List Int)
abbrev Factors := List (Nat × List Int)
def atI (r : List Int) (i : Ix) := r[i.val]?.getD 0
def entry (M : Table) (i j : Ix) := atI (M[i.val]?.getD []) j
/-- After clearing denominators, reserve one diagonal square for each active
word. The remaining summands are integer outer products with natural weights. -/
def factorEntry (D : Nat) (skip : Bool) (F : Factors) (i j : Ix) : Int :=
  (if i == j && !(skip && i == 0) then (D : Int) else 0) +
    (F.map fun (p,r) => (p : Int) * atI r i * atI r j).sum
def Good (D : Nat) (skip : Bool) (F : Factors) (M : Table) :=
  ∀ i j : Ix, (D : Int) * 100 * entry M i j = factorEntry D skip F i j
