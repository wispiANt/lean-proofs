module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! Common-bias three-row definitions. The indexed intersection and omission
families follow the conventions of the Erdős–Frankl cross project (EF.Challenge). -/
open Finset
namespace FW
noncomputable section

abbrev Family (n : ℕ) := Finset (Finset (Fin n))
variable {n : ℕ}

def P : ℝ := (1 + Real.sqrt 17) / 8

def mass (p : ℝ) (G : Family n) : ℝ :=
  ∑ X ∈ G, p ^ X.card * (1 - p) ^ (n - X.card)

def Cross (F : Fin 3 → Family n) : Prop :=
  ∀ X : Fin 3 → Finset (Fin n), (∀ i, X i ∈ F i) →
    2 ≤ (univ.filter fun x => ∀ i, x ∈ X i).card

def ThreeWise (G : Family n) : Prop := Cross (fun _ => G)

def star (C : Finset (Fin n)) : Family n := univ.filter fun X => C ⊆ X

def four (C : Finset (Fin n)) : Family n := univ.filter fun X => (C \ X).card ≤ 1

def Extremal (p : ℝ) (F : Fin 3 → Family n) : Prop :=
  (∃ C : Finset (Fin n), C.card = 2 ∧ ∀ i, F i = star C) ∨
  (p = P ∧ 5 ≤ n ∧ ∃ C : Finset (Fin n), C.card = 5 ∧ ∀ i, F i = four C)

end
end FW
