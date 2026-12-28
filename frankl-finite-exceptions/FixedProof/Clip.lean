module

public import FixedProof.Definitions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Curved
open Finset

/-- Lemma 61. Normalize by the positive difference of the side means. -/
theorem score_mono {x y μ d : ℝ} (hd : 0 < d) (h : x ≤ y) :
    score x μ d ≤ score y μ d :=
  div_le_div_of_nonneg_right (sub_le_sub_right h μ) hd.le

theorem cross {x y μ ν : ℝ} (hd : μ < ν) (h : x ≤ y) :
    score x μ (ν - μ) - score y ν (ν - μ) ≤ 1 := by
  unfold score
  rw [← sub_div, div_le_iff₀ (sub_pos.mpr hd)]
  linarith

/-- The inside count is K+j, the outside count is d-K-j and p=m/n here. -/
theorem offset (Z K j d p : ℝ) :
    Z - (K+j)*(1-p) + (d-K-j)*p = Z - j + (d*p-K) := by ring

/-- Lemma 62(a). Keep the original decision at both endpoints. -/
theorem exchange {b D j Z x y : ℝ} {f g : Prop} (h : x-y ≤ 1) (fg : f → g)
    (a : accept b D (j-Z) f) : accept b D (j-1-(Z-x+y)) g := by
  refine ⟨by linarith [a.1], ?_⟩
  rcases a.2 with hz | hf
  · left
    linarith
  · exact Or.inr (fg hf)

/-- A forbidden partition remains forbidden outside the designation exception.
The distinguished row is any row newly accepted by the lower clip. -/
theorem partition {r : ℕ} (hr : 2 ≤ r) {D : ℝ} (hD : 0 ≤ D)
    (z : Fin r → ℝ) (f : Fin r → Prop) (bad : ¬ ∀ i, f i)
    (mass : 1-D/2 ≤ ∑ i, z i) :
    ¬ ∀ i, accept (r-1 : ℝ) D (z i) (f i) := by
  classical
  intro ha
  obtain ⟨i, hi⟩ := not_forall.mp bad
  have low := (ha i).2.resolve_right hi
  have rest := sum_le_sum (s := univ.erase i) (fun j _ => (ha j).1)
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at rest
  rw [← add_sum_erase _ _ (mem_univ i)] at mass
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') hD]

end Curved

namespace Curved

/-- The two Taylor comparisons in §18, with u = exp(A s / 2) and
v = exp(-A s / 2). These forms include s = 0. -/
theorem forward {u q : ℝ} (hu : 1 ≤ u) (hq : 1/2 ≤ q) :
    u - 1 ≤ q * (u^2 - 1) := by
  have h : 0 ≤ u^2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hq h, sq_nonneg (u - 1)]

theorem backward {v w : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1) (hw : w ≤ v) :
    1 - v ≤ (1 - w/2) * (1 - v^2) := by
  have t := mul_le_mul_of_nonneg_right hw (show 0 ≤ 1 - v^2 by nlinarith)
  nlinarith [mul_nonneg hv0 (sq_nonneg (1-v))]

/-- Eliminate the tilted term using 59 before dividing out the positive scale. -/
theorem eliminate {ψ tilt κ cost moment err₁ err₂ err₃ : ℝ} (hk : 0 ≤ κ)
    (curve : ψ - κ * tilt ≤ -(1-κ)*cost + err₁)
    (upper : tilt ≤ -cost + err₂) (lower : -moment - err₃ ≤ ψ) :
    cost ≤ moment + err₁ + κ*err₂ + err₃ := by
  linarith [mul_le_mul_of_nonneg_left upper hk]

end Curved
