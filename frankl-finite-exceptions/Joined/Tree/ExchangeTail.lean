module

public import Joined.Tree.CurvatureTail

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

theorem cubic_step_bound (z d u : ℝ) (hu : 0 < u) (hd : |d| ≤ u/2) :
    |(max 0 (z+d-u))^3 - (max 0 (z-u))^3| ≤
      12*|d| *(if u/2 < z then z^2 else 0) := by
  let a := max 0 (z+d-u)
  let b := max 0 (z-u)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : 0 ≤ b := le_max_left _ _
  have hab : |a-b| ≤ |d| := by
    rw [abs_le]
    obtain ⟨hneg,hpos⟩ := abs_le.mp (le_refl |d|)
    constructor
    · have h : b ≤ a+|d| := by
        apply max_le
        · positivity
        · have hh := le_max_right 0 (z+d-u)
          change z+d-u ≤ a at hh
          linarith
      linarith
    · have h : a ≤ b+|d| := by
        apply max_le
        · positivity
        · have hh := le_max_right 0 (z-u)
          change z-u ≤ b at hh
          linarith
      linarith
  by_cases hz : u/2 < z
  · rw [ite_eq_left hz]
    have ha' : a ≤ 2*z := by
      apply max_le
      · linarith
      · linarith [(le_abs_self d).trans hd]
    have hb' : b ≤ 2*z := by apply max_le <;> linarith
    rw [show a^3-b^3 = (a-b)*(a^2+a*b+b^2) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ a^2+a*b+b^2)]
    have hc : a^2+a*b+b^2 ≤ 12*z^2 := by
      nlinarith only [pow_le_pow_left₀ ha ha' 2, pow_le_pow_left₀ hb hb' 2,
        mul_le_mul ha' hb' hb (by linarith : 0 ≤ 2*z)]
    calc
      _ ≤ |d| * (12*z^2) := mul_le_mul hab hc (by positivity) (by positivity)
      _ = _ := by ring
  · rw [ite_eq_right hz]
    have hza : z+d-u ≤ 0 := by linarith [(le_abs_self d).trans hd]
    have hzb : z-u ≤ 0 := by linarith
    simp [max_eq_left hza,max_eq_left hzb]

/-- Use the cubic exchange identity at a positive threshold. The
weighted jump-square tail is the quantity controlled by the
pair-conditioned score estimate in (24.8). -/
theorem exchange_cubic_tail
    (S : Finset Ω) (w Z Δ : Ω → ℝ) (u κ V : ℝ)
    (hu : 0 < u) (hκ : 0 < κ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hstep : ∀ x ∈ S, |Δ x| ≤ u/2)
    (hid : (2*κ)*(∑ x ∈ S, w x*(Z x*(max 0 (Z x-u))^3)) =
      ∑ x ∈ S, w x*Δ x*((max 0 (Z x+Δ x-u))^3-(max 0 (Z x-u))^3))
    (hcond : (∑ x ∈ S, w x*(Δ x)^2*(if u/2 < Z x then (Z x)^2 else 0)) ≤ V) :
    (∑ x ∈ S, w x*(Z x*(max 0 (Z x-u))^3)) ≤ 6*V/κ := by
  have hbound : (∑ x ∈ S, w x*Δ x*((max 0 (Z x+Δ x-u))^3-(max 0 (Z x-u))^3)) ≤
      12*(∑ x ∈ S, w x*(Δ x)^2*(if u/2 < Z x then (Z x)^2 else 0)) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    let r := (max 0 (Z x+Δ x-u))^3-(max 0 (Z x-u))^3
    have h := ((le_abs_self (Δ x*r)).trans_eq (abs_mul _ _)).trans
      (mul_le_mul_of_nonneg_left (cubic_step_bound _ _ _ hu (hstep x hx)) (abs_nonneg _))
    have h' := mul_le_mul_of_nonneg_left h (hw x hx)
    rw [show |Δ x| * (12*|Δ x| *(if u/2 < Z x then (Z x)^2 else 0)) =
      12*(Δ x)^2*(if u/2 < Z x then (Z x)^2 else 0) by
        rw [show |Δ x| * (12*|Δ x| *(if u/2 < Z x then (Z x)^2 else 0)) =
          12*|Δ x|^2*(if u/2 < Z x then (Z x)^2 else 0) by ring, sq_abs]] at h'
    calc
      _ = w x*(Δ x*r) := by dsimp [r]; ring
      _ ≤ _ := h'
      _ = _ := by ring
  apply (le_div_iff₀ hκ).mpr
  have h := hbound.trans (mul_le_mul_of_nonneg_left hcond (by norm_num : (0 : ℝ) ≤ 12))
  rw [← hid] at h
  linarith only [h]

end WindowTree
