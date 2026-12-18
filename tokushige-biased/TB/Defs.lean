module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

open Finset
namespace TB
noncomputable section

abbrev Family (n : ℕ) := Finset (Finset (Fin n))
variable {n : ℕ}

def P (t : ℕ) : ℝ := 2 / (Real.sqrt (4 * (t : ℝ) + 9) - 1)

def mass (p : ℝ) (G : Family n) : ℝ :=
  ∑ X ∈ G, p ^ X.card * (1 - p) ^ (n - X.card)

def Cross (t : ℕ) (F : Fin 3 → Family n) : Prop :=
  ∀ X : Fin 3 → Finset (Fin n), (∀ i, X i ∈ F i) →
    t ≤ (univ.filter fun x => ∀ i, x ∈ X i).card

def ThreeWise (t : ℕ) (G : Family n) : Prop := Cross t (fun _ => G)

def star (C : Finset (Fin n)) : Family n := univ.filter fun X => C ⊆ X

def omitOne (C : Finset (Fin n)) : Family n := univ.filter fun X => (C \ X).card ≤ 1

def Extremal (t : ℕ) (p : ℝ) (F : Fin 3 → Family n) : Prop :=
  (∃ C : Finset (Fin n), C.card = t ∧ ∀ i, F i = star C) ∨
  (p = P t ∧ t + 3 ≤ n ∧ ∃ C : Finset (Fin n), C.card = t + 3 ∧ ∀ i, F i = omitOne C)

end
end TB
