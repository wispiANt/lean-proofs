module

public import Dow.Critical
public import Dow.Maximum
public import Dow.Transition

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
open scoped Pointwise
namespace Dow

/-- For each fixed positive degree the maximum has logarithmic order.
The lower bound is attained as an inequality already at total size p. -/
theorem critical_order {r : ℕ} (hr : 0 < r) :
    ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime],
      (∀ (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)),
        A.Nonempty → B.Nonempty → p ≤ #A + #B → Admissible A B R r →
        (#(restricted A B R)ᶜ : ℝ) ≤ (269 * r / Real.log 2) * Real.log p) ∧
      (∃ (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)),
        A.Nonempty ∧ B.Nonempty ∧ #A + #B = p ∧ Admissible A B R r ∧
        (r / (2 * Real.log 18)) * Real.log p ≤ (#(restricted A B R)ᶜ : ℝ)) := by
  refine ⟨r^2,?_⟩
  intro p hp _
  have hp2 := (Fact.out : p.Prime).two_le
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hpr : (r:ℝ)^2 ≤ p := by exact_mod_cast hp
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h18 := Real.log_pos (by norm_num : (1:ℝ) < 18)
  have hle := Real.log_le_log (by norm_num : (0:ℝ) < 2) hp'
  have hrp := Real.log_le_log (by positivity : (0:ℝ) < (r:ℝ)^2) hpr
  rw [Real.log_pow] at hrp
  norm_num at hrp
  have hl : Real.log (2*p/(r:ℝ)) = Real.log 2 + Real.log p - Real.log r := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  obtain ⟨hu,hd⟩ := question41 hr (show r ≤ p by nlinarith)
  constructor
  · intro A B R ha hb hs hR
    refine (hu A B R ha hb hs hR).trans ?_
    rw [Real.logb,hl]
    have h₁ := Real.log_nonneg hr'
    have h₂ : Real.log 2 ≤ (r:ℝ) * Real.log p :=
      hle.trans (le_mul_of_one_le_left (h2.le.trans hle) hr')
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg r), mul_nonneg (Nat.cast_nonneg r) h₁]
  · obtain ⟨A,B,R,ha,hb,hs,hR,hd⟩ := hd
    refine ⟨A,B,R,ha,hb,hs,hR,le_trans ?_ hd.le⟩
    rw [hl]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hrp (Nat.cast_nonneg r), mul_nonneg (Nat.cast_nonneg r) h2.le]

/-- Question 4.2 at or above the explicit cutoff. No monotonicity assumption. -/
theorem question42_exact {r : ℕ} (hr : 0 < r) :
    ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime], ∀ h : ℕ, h + 2 ≤ p → cutoff r p ≤ h →
      IsGreatest (losses p r h) (exactLoss (p-h) r) := by
  obtain ⟨P,hP⟩ := above_cutoff hr
  exact ⟨P,fun p hp _ h hh hc => maximum_of_ordered hh (hP p hp h hc)⟩

end Dow
