module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

section
/-! Independent statements. These propositions assert no results. -/
open Finset
namespace EF
abbrev PointSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (PointSet n)
variable {n r : ℕ}

def Cross (t : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) →
    t ≤ (univ.filter fun x => ∀ i, x ∈ X i).card

def omissions (C : PointSet n) (a : ℕ) : Family n :=
  univ.filter fun X => (C \ X).card ≤ a

noncomputable section
def μ (p : ℝ) (F : Family n) := ∑ X ∈ F, p^X.card * (1-p)^(n-X.card)
def odds (p : ℝ) := (1-p)/p
end
end EF
end

section
/-! Tokushige 2304.13466v3 pp. 2–3 and 10. We supply the missing separator
in Conjecture 2, reading R, F₁ and F₂ as separate competitors. -/
open Finset EF
noncomputable section
namespace TokThreshold
variable {n : ℕ}

def Triple (t : ℕ) (A : Family n) := Cross t (fun _ : Fin 3 => A)

def InStar (t : ℕ) (A : Family n) :=
  ∃ C : PointSet n, C.card = t ∧ ∀ X ∈ A, C ⊆ X

def Eligible (t : ℕ) (A : Family n) := Triple t A ∧ ¬ InStar t A

def block (n k : ℕ) : PointSet n := univ.filter fun i => i.val < k

def R (n t : ℕ) : Family n :=
  univ.filter fun X => (block n (t+1) ⊆ X ∧ (X \ block n (t+1)).Nonempty) ∨
    X.card + 1 = n

def F (n t i : ℕ) : Family n := omissions (block n (t+3*i)) i

def critical (t : ℕ) : ℝ := 2 / (Real.sqrt (4*(t : ℝ)+9)-1)

def rMass (n t : ℕ) (p : ℝ) :=
  let L := n-t-1
  p^(t+1)*(1-(1-p)^L)+((t : ℝ)+1)*(1-p)*p^(t+L)

def fMass (t : ℕ) (p : ℝ) :=
  p^(t+2)*((t : ℝ)+3-((t : ℝ)+2)*p)

def Models : Prop :=
  ∀ n t : ℕ, 4 ≤ t → t+3 ≤ n → ∀ p : ℝ, 0 < p → p ≤ critical t →
    Eligible t (R n t) ∧ Eligible t (F n t 1) ∧
    μ p (R n t) = rMass n t p ∧ μ p (F n t 1) = fMass t p ∧
    (t+6 ≤ n → Eligible t (F n t 2))

def Maximum : Prop :=
  ∀ n t : ℕ, 4 ≤ t → t+3 ≤ n → ∀ p : ℝ, 0 < p → p ≤ critical t →
    IsGreatest {w : ℝ | ∃ A : Family n, Eligible t A ∧ μ p A = w}
      (max (rMass n t p) (fMass t p))

def ConjectureTwo : Prop :=
  ∀ n t : ℕ, 4 ≤ t → t+6 ≤ n → ∀ p : ℝ, 0 < p → p ≤ critical t →
    ∀ A : Family n, Triple t A →
      max (μ p (R n t)) (max (μ p (F n t 1)) (μ p (F n t 2))) < μ p A →
        InStar t A

def Small : Prop :=
  ∀ n t : ℕ, t ≤ n → n < t+3 → ∀ A : Family n, ¬ Eligible t A

def Increasing (A : Family n) := ∀ X ∈ A, ∀ Y : PointSet n, X ⊆ Y → Y ∈ A

def Pair (s : ℕ) (A : Family n) := ∀ X ∈ A, ∀ Y ∈ A, s ≤ (X ∩ Y).card

def Reflection : Prop :=
  ∀ m s : ℕ, ∀ H : Family m, Increasing H → Pair s H →
    ∀ u : ℝ, 0 < u → u ≤ 1/2 → ((1-u)/u)^s * μ u H ≤ μ (1-u) H

def Interpolation : Prop :=
  ∀ m s : ℕ, ∀ H : Family m, Increasing H → Pair s H →
    ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1/2 → μ u H ≤ (u/v)^s * μ v H

def Shifted (A : Family n) :=
  ∀ X ∈ A, ∀ i j : Fin n, i < j → i ∉ X → j ∈ X → insert i (X.erase j) ∈ A

def SectionBound : Prop :=
  ∀ n t : ℕ, 1 ≤ t → ∀ A : Family n, Eligible t A → Increasing A → Shifted A →
    (∃ X ∈ A, ∃ Y ∈ A, (X ∩ Y).card = t+1) →
    ∀ p : ℝ, 0 < p → p ≤ 1/2 → ∃ x : ℝ, 0 ≤ x ∧
      μ p A / p^(t+1) ≤ 1 + (odds p - odds p ^ 2)*x + t*odds p*min x (p^2)
end TokThreshold
end
end

/-! Conjecture 2 in v3 lacks a separator. We read R, F₁ and F₂ separately. -/
namespace TokThreshold

theorem models : Models := by sorry
theorem maximum : Maximum := by sorry
theorem conjectureTwo : ConjectureTwo := by sorry
theorem small : Small := by sorry
theorem reflection : Reflection := by sorry
theorem interpolation : Interpolation := by sorry
theorem sectionBound : SectionBound := by sorry

end TokThreshold
