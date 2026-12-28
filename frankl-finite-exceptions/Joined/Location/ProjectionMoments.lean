module

public import Joined.Location.ProjectionSlice

@[expose] public section

namespace Location

open Finset LastTools

variable {α : Type*} [DecidableEq α]

private theorem abs_add_pow_three (a b : ℝ) :
    |a+b|^3 ≤ 4*(|a|^3+|b|^3) := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) 3).trans ?_
  nlinarith only [mul_nonneg (show 0 ≤ |a|+|b| from by positivity) (sq_nonneg (|a|-|b|))]

private theorem abs_add_pow_four (a b : ℝ) :
    (a+b)^4 ≤ 8*(a^4+b^4) := by
  have hpow (x : ℝ) : |x|^4 = x^4 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]
  rw [← hpow (a+b), ← hpow a, ← hpow b]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) 4).trans ?_
  nlinarith only [
    mul_nonneg (sq_nonneg (|a|-|b|)) (show 0 ≤ 7*|a|^2+10*|a| * |b|+7*|b|^2 by positivity)]

/-- A uniform moment bound for the positive-part approximation. Its
constants are independent of the size and density of the slice. -/
theorem slice_posPart_error_of_moments (M : Finset α) (k : ℕ) (hk : k ≤ M.card)
    (u : α → ℝ) (hu : ∑ i ∈ M, u i = 0) (h₂ : 0 < ∑ i ∈ M, u i^2)
    (A B C : ℝ) (hB₀ : 0 ≤ B)
    (h₃ : (∑ i ∈ M, |u i|^3) ≤ A * ∑ i ∈ M, u i^2)
    (h₄ : (∑ i ∈ M, (u i)^4) ≤ B^2 * ∑ i ∈ M, u i^2)
    (hC : √(∑ i ∈ M, u i^2) / M.card ≤ C) :
    |smean M k (fun X => max (∑ i ∈ X, u i) 0) -
      √(vfac M k * ∑ i ∈ M, u i^2) * phi 0| ≤ 2*(A+B+C) := by
  have hs : 0 < √(∑ i ∈ M, u i^2) := Real.sqrt_pos.mpr h₂
  have hs₂ := Real.sq_sqrt h₂.le
  have hB : √(∑ i ∈ M, u i^4) / √(∑ i ∈ M, u i^2) ≤ B := by
    rw [div_le_iff₀ hs]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hB₀ hs.le)).mp
    rw [mul_pow, hs₂, Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)]
    exact h₄
  have hA := (div_le_iff₀ h₂).mpr h₃
  have hC' : ((∑ i ∈ M, u i^2) / M.card) / √(∑ i ∈ M, u i^2) =
      √(∑ i ∈ M, u i^2) / M.card := by
    nth_rw 1 [← hs₂]
    field_simp
  refine (slice_posPart hk hu h₂).trans ?_
  rw [add_div, hC']
  linarith only [hA,hB,hC]

/-- Cubic and fourth moment bounds for the two signs of the perturbation.
The bounded direction contributes through its second moment. -/
theorem projection_perturbation_moments (M : Finset α) (v w : α → ℝ)
    (b t D : ℝ) (hb : 0 ≤ b) (ht : |t| ≤ √b) (hD : 0 ≤ D)
    (hv : ∀ x ∈ M, |v x| ≤ b) (hw : ∀ x ∈ M, |w x| ≤ D)
    (hw₂ : ∑ x ∈ M, w x^2 ≤ ∑ x ∈ M, v x^2)
    (hb₁ : b ≤ 1) :
    ((∑ x ∈ M, |v x+t*w x|^3) ≤ 4*(1+D)*b * ∑ x ∈ M, v x^2) ∧
      ((∑ x ∈ M, (v x+t*w x)^4) ≤ 8*(1+D^2)*b^2 * ∑ x ∈ M, v x^2) := by
  have ht₂ : t^2 ≤ b := by
    rw [← sq_abs t, ← Real.sq_sqrt hb]
    exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).2 ht
  have hroot : √b ≤ 1 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
    rw [Real.sq_sqrt hb, one_pow]
    exact hb₁
  have ht₃ : |t|^3 ≤ b := by
    rw [pow_succ, sq_abs]
    calc
      _ ≤ b * |t| := mul_le_mul_of_nonneg_right ht₂ (abs_nonneg _)
      _ ≤ _ := mul_le_of_le_one_right hb (ht.trans hroot)
  have ht₄ : t^4 ≤ b^2 := by
    rw [show t^4 = (t^2)^2 by ring]
    exact (sq_le_sq₀ (sq_nonneg _) hb).2 ht₂
  constructor
  · have hpoint : ∀ x ∈ M, |v x + t*w x|^3 ≤ 4*(b*(v x)^2 + b*D*(w x)^2) := by
      intro x hx
      refine (abs_add_pow_three _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
      · rw [pow_succ, sq_abs]
        simpa only [mul_comm ((v x)^2)] using mul_le_mul_of_nonneg_left (hv x hx) (sq_nonneg (v x))
      · rw [abs_mul, mul_pow, pow_succ (|w x|), sq_abs]
        calc
          _ ≤ b * ((w x)^2 * D) := mul_le_mul ht₃
            (mul_le_mul_of_nonneg_left (hw x hx) (sq_nonneg _)) (by positivity) hb
          _ = _ := by ring
    calc
      _ ≤ ∑ x ∈ M, 4*(b*(v x)^2+b*D*(w x)^2) := sum_le_sum hpoint
      _ = 4*(b*(∑ x ∈ M, v x^2)+b*D*(∑ x ∈ M, w x^2)) := by rw [mul_sum, mul_sum, ← sum_add_distrib, ← mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hw₂ (mul_nonneg hb hD)
        linarith only [h]
  · have hpoint : ∀ x ∈ M, (v x+t*w x)^4 ≤ 8*(b^2*(v x)^2 + b^2*D^2*(w x)^2) := by
      intro x hx
      refine (abs_add_pow_four _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
      · have h := (sq_le_sq₀ (abs_nonneg _) hb).2 (hv x hx)
        rw [sq_abs] at h
        nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (v x))]
      · have h := (sq_le_sq₀ (abs_nonneg _) hD).2 (hw x hx)
        rw [sq_abs] at h
        rw [mul_pow]
        calc
          _ = t^4*((w x)^2*(w x)^2) := by ring
          _ ≤ b^2*((w x)^2*D^2) := mul_le_mul ht₄
            (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (by positivity) (by positivity)
          _ = _ := by ring
    calc
      _ ≤ ∑ x ∈ M, 8*(b^2*(v x)^2+b^2*D^2*(w x)^2) := sum_le_sum hpoint
      _ = 8*(b^2*(∑ x ∈ M, v x^2)+b^2*D^2*(∑ x ∈ M, w x^2)) := by rw [mul_sum, mul_sum, ← sum_add_distrib, ← mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hw₂ (show 0 ≤ b^2*D^2 by positivity)
        linarith only [h]

end Location
