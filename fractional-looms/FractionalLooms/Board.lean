module
public import FractionalLooms.Defs

@[expose] public section
namespace Loom
open Finset
abbrev P := Fin 5
abbrev T := Fin 25
def size (i : T) : ℕ := if i.val < 15 then 3 else 2
abbrev Cell := Σ i : T, Fin (size i)
def pts (i : T) : Finset P :=
  let p : P := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
  if i.val < 10 then {p, p+1} else if i.val < 15 then {p, p+2} else {p}
def star (p : P) : Finset T := univ.filter fun i => p ∈ pts i
def block (i : T) : Finset Cell := univ.image (Sigma.mk i)
def fill (s : Finset T) := s.biUnion block
def Spans (s : Finset T) := ∀ p, ∃ i ∈ s, p ∈ pts i
def A : Family Cell := {e | ∃ s, Spans s ∧ (∑ i ∈ s, size i) = 8 ∧ e = fill s}
def B : Family Cell := {e | ∃ p, e.image Sigma.fst = star p ∧ e.card = 8}
end Loom
