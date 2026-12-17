module

public import KneserGrundy.Definitions

@[expose] public section
namespace KneserGrundy
open Finset

variable {N : ℕ}

def upper (u : ℕ) (L : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  (univ.powersetCard u).filter fun s => ∃ a ∈ L, a ⊆ s

def common (u : ℕ) (L R : Finset (Finset (Fin N))) := upper u L ∩ upper u R

@[simp] theorem mem_upper {u : ℕ} {L : Finset (Finset (Fin N))} {s : Finset (Fin N)} :
    s ∈ upper u L ↔ s.card = u ∧ ∃ a ∈ L, a ⊆ s := by
  simp [upper]

end KneserGrundy
