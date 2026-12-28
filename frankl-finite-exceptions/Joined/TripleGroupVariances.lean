module

public import Joined.TripleWeightBounds

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_group_variances (r W : ℝ) (v : ℝ≥0) (hr : 4 ≤ r)
    (hv : (v:ℝ) = (1-1/r)*W) :
    let a := 1/(r-1)
    let σ := (1+a)*(1-2*a)*(v:ℝ)
    0 ≤ a ∧ a ≤ 1/2 ∧ 1/(r-2) = a/(1-a) ∧ 2/(r-1) = 2*a ∧
    1*(1-1/(1+1))*2^2*W = (Real.sqrt (2*(1+a)*(v:ℝ)))^2 ∧
    (1-1/(r-1))*W = (Real.sqrt ((1-a^2)*(v:ℝ)))^2 ∧
    2*(1-2/(2+1))*(3/2)^2*W = (Real.sqrt (3/2*(1+a)*(v:ℝ)))^2 ∧
    (1-1/(r-2))*W = (Real.sqrt (σ/(1-a)))^2 ∧
    2*(1-2/(r-1))*W = (Real.sqrt (2*σ))^2 := by
  intro a σ
  have hr' : 0 < r := by linarith
  have h₁ : 0 < r-1 := by linarith
  have h₂ : 0 < r-2 := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1/2 := (div_le_iff₀ h₁).mpr (by linarith)
  have hh : 0 < 1-a := by linarith
  have hs : 0 ≤ σ := mul_nonneg (mul_nonneg (by positivity) (by linarith)) v.coe_nonneg
  have he : 1-a = (r-2)/(r-1) := by unfold a; field_simp; ring
  have hl : 1+a = r/(r-1) := by unfold a; field_simp; ring
  have hx : (1+a)*(v:ℝ) = W := by rw [hl,hv]; field_simp <;> ring
  refine ⟨ha,ha',?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; unfold a; field_simp
  · unfold a; ring
  · rw [Real.sq_sqrt (by positivity)]; linarith
  · rw [Real.sq_sqrt (mul_nonneg (by nlinarith) v.coe_nonneg)]
    change (1-a)*W = _
    rw [← hx]; ring
  · rw [Real.sq_sqrt (by positivity)]; linarith
  · rw [Real.sq_sqrt (by positivity)]
    unfold σ
    rw [mul_right_comm (1+a),hx,he]
    unfold a
    field_simp
    <;> ring
  · rw [Real.sq_sqrt (by positivity)]
    unfold σ
    rw [mul_right_comm (1+a),hx]
    unfold a
    ring

end Window.Pairs
