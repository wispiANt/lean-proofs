module

public import Joined.Mean.DeltaMoment

@[expose] public section

/-! From the full to the free score of one row (33.1), as finite inequalities. `e` is the
normalized error and `x` the normalized score of the full row, `s = Δ/P`. -/

open Finset
open scoped BigOperators

namespace WindowMean

/-- The weight of (33.1). -/
noncomputable def lineWeight (c A x : ℝ) : ℝ := Real.exp (-(c*x^2)/2-A*|x|)

theorem lineWeight_pos (c A x : ℝ) : 0 < lineWeight c A x := Real.exp_pos _

theorem lineWeight_le_one {c A : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (x : ℝ) : lineWeight c A x ≤ 1 := by
  refine Real.exp_le_one_iff.mpr ?_
  have := mul_nonneg hA (abs_nonneg x)
  have := mul_nonneg hc (sq_nonneg x)
  linarith

theorem lineWeight_shift {c A x s : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hs : |s| ≤ 1) :
    lineWeight c (A+c) (x-s) ≤ Real.exp (A+c)*lineWeight c A x := by
  unfold lineWeight
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h₁ : |x|-1 ≤ |x-s| := by have := abs_sub_abs_le_abs_sub x s; linarith
  have h₂ : x*s ≤ |x| := by
    calc x*s ≤ |x*s| := le_abs_self _
      _ = |x| * |s| := abs_mul _ _
      _ ≤ |x| * 1 := by gcongr
      _ = _ := mul_one _
  have h₃ := mul_le_mul_of_nonneg_left h₁ (add_nonneg hA hc)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hc
  have h₅ := mul_nonneg hc (sq_nonneg s)
  nlinarith

variable {Ω : Type*} [Fintype Ω]

/-- Cauchy's inequality for a square on an event where `s` is large. -/
theorem large_shift (p e s : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) {δ M₂ M₄ : ℝ} (hδ : 0 < δ)
    (hM₂ : 0 ≤ M₂) (hM₄ : 0 ≤ M₄) (h₂ : ∑ i, p i*s i^2 ≤ M₂^2) (h₄ : ∑ i, p i*e i^4 ≤ M₄^2) :
    ∑ i, p i*(if δ < |s i| then e i^2 else 0) ≤ M₄*(M₂/δ) := by
  have hpt (i) : p i*(if δ < |s i| then e i^2 else 0) ≤
      (Real.sqrt (p i)*e i^2)*(Real.sqrt (p i)*(|s i|/δ)) := by
    have hm := Real.mul_self_sqrt (hp i)
    have : (if δ < |s i| then e i^2 else 0) ≤ e i^2*(|s i|/δ) := by
      split_ifs with h
      · exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_div hδ).mpr h.le)
      · positivity
    calc _ ≤ p i*(e i^2*(|s i|/δ)) := mul_le_mul_of_nonneg_left this (hp i)
      _ = (Real.sqrt (p i)*Real.sqrt (p i))*(e i^2*(|s i|/δ)) := by rw [hm]
      _ = _ := by ring
  refine (sum_le_sum fun i _ => hpt i).trans ?_
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (p i)*e i^2)
    fun i => Real.sqrt (p i)*(|s i|/δ)
  have e₁ : ∑ i, (Real.sqrt (p i)*e i^2)^2 = ∑ i, p i*e i^4 :=
    sum_congr rfl fun i _ => by rw [mul_pow,Real.sq_sqrt (hp i)]; ring
  have e₂ : ∑ i, (Real.sqrt (p i)*(|s i|/δ))^2 = (∑ i, p i*s i^2)/δ^2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [mul_pow,Real.sq_sqrt (hp i),div_pow,sq_abs]; ring
  rw [e₁,e₂] at hcs
  refine abs_le_of_sq_le_sq' (hcs.trans ?_) (by positivity) |>.2
  rw [mul_pow,div_pow]
  have : 0 ≤ ∑ i, p i*s i^2 := sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  gcongr

/-- **(33.1), free coordinates.** -/
theorem free_weighted (p e x s : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) {c A M₁ M₂ M₄ : ℝ} (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hM₂ : 0 ≤ M₂) (hM₄ : 0 ≤ M₄) (h₁ : ∑ i, p i*(e i^2*lineWeight c A (x i)) ≤ M₁)
    (h₂ : ∑ i, p i*s i^2 ≤ M₂^2) (h₄ : ∑ i, p i*e i^4 ≤ M₄^2) :
    ∑ i, p i*((e i+s i)^2*lineWeight c (A+c) (x i-s i)) ≤
      2*Real.exp (A+c)*M₁+2*M₄*M₂+2*M₂^2 := by
  have hpt (i) : (e i+s i)^2*lineWeight c (A+c) (x i-s i) ≤
      2*Real.exp (A+c)*(e i^2*lineWeight c A (x i)) +
        2*(if 1 < |s i| then e i^2 else 0) + 2*s i^2 := by
    have hw₀ := (lineWeight_pos c (A+c) (x i-s i)).le
    have hw₁ := lineWeight_le_one hc (add_nonneg hA hc) (x i-s i)
    have hw₂ := (lineWeight_pos c A (x i)).le
    have hsq : (e i+s i)^2 ≤ 2*e i^2+2*s i^2 := by nlinarith [sq_nonneg (e i-s i)]
    have hs₁ : s i^2*lineWeight c (A+c) (x i-s i) ≤ s i^2 := mul_le_of_le_one_right (sq_nonneg _) hw₁
    have hmain : e i^2*lineWeight c (A+c) (x i-s i) ≤
        Real.exp (A+c)*(e i^2*lineWeight c A (x i)) + (if 1 < |s i| then e i^2 else 0) := by
      split_ifs with h
      · have := mul_le_of_le_one_right (sq_nonneg (e i)) hw₁
        have : 0 ≤ Real.exp (A+c)*(e i^2*lineWeight c A (x i)) := by positivity
        linarith
      · have := mul_le_mul_of_nonneg_left (lineWeight_shift (x := x i) hc hA (not_lt.mp h)) (sq_nonneg (e i))
        linarith
    have := mul_le_mul_of_nonneg_right hsq hw₀
    linarith
  have hl := large_shift p e s hp one_pos hM₂ hM₄ h₂ h₄
  rw [div_one] at hl
  calc _ ≤ ∑ i, p i*(2*Real.exp (A+c)*(e i^2*lineWeight c A (x i)) +
        2*(if 1 < |s i| then e i^2 else 0) + 2*s i^2) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hp i)
    _ = 2*Real.exp (A+c)*(∑ i, p i*(e i^2*lineWeight c A (x i))) +
        2*(∑ i, p i*(if 1 < |s i| then e i^2 else 0)) + 2*∑ i, p i*s i^2 := by
        rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ 2*Real.exp (A+c)*M₁+2*(M₄*M₂)+2*M₂^2 := by gcongr
    _ = _ := by ring

/-- **The large errors**, free coordinates. -/
theorem free_large (p e s : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) {δ M₂ M₃ M₄ : ℝ} (hδ : 0 < δ)
    (hM₂ : 0 ≤ M₂) (hM₄ : 0 ≤ M₄) (h₂ : ∑ i, p i*s i^2 ≤ M₂^2)
    (h₃ : ∑ i, p i*(if 2*δ < |e i| then e i^2 else 0) ≤ M₃) (h₄ : ∑ i, p i*e i^4 ≤ M₄^2) :
    ∑ i, p i*(if 3*δ < |e i+s i| then (e i+s i)^2 else 0) ≤ 2*M₃+2*M₄*(M₂/δ)+2*M₂^2 := by
  have hpt (i) : (if 3*δ < |e i+s i| then (e i+s i)^2 else 0) ≤
      2*(if 2*δ < |e i| then e i^2 else 0) + 2*(if δ < |s i| then e i^2 else 0) + 2*s i^2 := by
    have hsq : (e i+s i)^2 ≤ 2*e i^2+2*s i^2 := by nlinarith [sq_nonneg (e i-s i)]
    have h₀ := sq_nonneg (e i)
    have h₀' := sq_nonneg (s i)
    split_ifs with h h' h'' h'' h' h'' h'' <;> try linarith
    exfalso
    have := abs_add_le (e i) (s i)
    linarith
  have hl := large_shift p e s hp hδ hM₂ hM₄ h₂ h₄
  calc _ ≤ ∑ i, p i*(2*(if 2*δ < |e i| then e i^2 else 0) +
        2*(if δ < |s i| then e i^2 else 0) + 2*s i^2) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hp i)
    _ = 2*(∑ i, p i*(if 2*δ < |e i| then e i^2 else 0)) +
        2*(∑ i, p i*(if δ < |s i| then e i^2 else 0)) + 2*∑ i, p i*s i^2 := by
        rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ 2*M₃+2*(M₄*(M₂/δ))+2*M₂^2 := by gcongr
    _ = _ := by ring

end WindowMean
