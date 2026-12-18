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

namespace TB
variable {t n : ℕ} {p : ℝ}

theorem conjecture (ht : 2 ≤ t) (ht' : t ≤ 14) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ P t)
    (G : Family n) (hg : ThreeWise t G) :
    mass p G ≤ p ^ t ∧ (mass p G = p ^ t ↔
      (∃ C : Finset (Fin n), C.card = t ∧ G = star C) ∨
      (p = P t ∧ t + 3 ≤ n ∧ ∃ C : Finset (Fin n), C.card = t + 3 ∧ G = omitOne C)) := by sorry

theorem product_bound (ht : 2 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ P t)
    (F : Fin 3 → Family n) (hc : Cross t F) :
    (∏ i, mass p (F i)) ≤ p ^ (3*t) ∧
    ((∏ i, mass p (F i)) = p ^ (3*t) ↔ Extremal t p F) := by sorry

theorem diagonal_bound (ht : 2 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ P t)
    (G : Family n) (hg : ThreeWise t G) :
    mass p G ≤ p ^ t ∧ (mass p G = p ^ t ↔
      (∃ C : Finset (Fin n), C.card = t ∧ G = star C) ∨
      (p = P t ∧ t + 3 ≤ n ∧ ∃ C : Finset (Fin n), C.card = t + 3 ∧ G = omitOne C)) := by sorry

theorem attainment (ht : 2 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ P t)
    (F : Fin 3 → Family n) (he : Extremal t p F) :
    Cross t F ∧ (∏ i, mass p (F i)) = p ^ (3*t) := by sorry

theorem critical_two (hn : 2 ≤ n) (F : Fin 3 → Family n)
    (hc : Cross 2 F) (hne : ∀ i, (F i).Nonempty) :
    (∑ i, (mass (P 2) (F i) / P 2 ^ 2) ^ ((9 : ℝ) / 20)) ≤ (3 : ℝ) := by sorry

theorem critical_three (hn : 3 ≤ n) (F : Fin 3 → Family n)
    (hc : Cross 3 F) (hne : ∀ i, (F i).Nonempty) :
    (∑ i, (mass (P 3) (F i) / P 3 ^ 3) ^ ((1 : ℝ) / 5)) ≤ (3 : ℝ) := by sorry

end TB
