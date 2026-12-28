module

public import Joined.EntropyLemmas

@[expose] public section

open Finset WindowCompare

namespace WindowRanks

private theorem sqrt_gap_le_entropy_term (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ p * Real.log (p / q) - p + q := by
  rcases hp.eq_or_lt with hp₀ | hp₀
  · simp [← hp₀, Real.sq_sqrt hq]
  have hq₀ := hs hp₀
  let x := Real.sqrt q / Real.sqrt p
  have hx : 0 < x := div_pos (Real.sqrt_pos.2 hq₀) (Real.sqrt_pos.2 hp₀)
  have hlogs : Real.log (p / q) = -2 * Real.log x := by
    have hps := ne_of_gt (Real.sqrt_pos.2 hp₀)
    have hqs := ne_of_gt (Real.sqrt_pos.2 hq₀)
    have hpa : Real.log p = 2 * Real.log (Real.sqrt p) := by
      conv_lhs => rw [← Real.sq_sqrt hp, Real.log_pow]
      norm_num
    have hqa : Real.log q = 2 * Real.log (Real.sqrt q) := by
      conv_lhs => rw [← Real.sq_sqrt hq, Real.log_pow]
      norm_num
    dsimp only [x]
    rw [Real.log_div hp₀.ne' hq₀.ne', Real.log_div hqs hps, hpa, hqa]
    ring
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hp
  have hpx : p * x = Real.sqrt p * Real.sqrt q := by
    dsimp [x]
    rw [← mul_div_assoc]
    apply (div_eq_iff (ne_of_gt (Real.sqrt_pos.2 hp₀))).mpr
    calc
      p * Real.sqrt q = (Real.sqrt p)^2 * Real.sqrt q := by rw [Real.sq_sqrt hp]
      _ = Real.sqrt p * Real.sqrt q * Real.sqrt p := by ring
  have hh : p * Real.log x ≤ Real.sqrt p * Real.sqrt q - p := by
    rwa [mul_sub, hpx, mul_one] at hmul
  rw [hlogs]
  nlinarith only [hh, Real.sq_sqrt hp, Real.sq_sqrt hq]

/-- Event probability changes by at most twice the square root of the finite
relative entropy. This suffices after sampling the complement of the pools. -/
theorem pool_event_probability_error {Ω : Type*} (S B : Finset Ω) (hB : B ⊆ S)
    (p q : Ω → ℝ) (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x)
    (hp₁ : ∑ x ∈ S, p x = 1) (hq₁ : ∑ x ∈ S, q x = 1)
    (hs : ∀ x ∈ S, 0 < p x → 0 < q x) :
    |(∑ x ∈ B, p x) - ∑ x ∈ B, q x| ≤ 2 * Real.sqrt (relativeEntropy S p q) := by
  let f (x : Ω) := Real.sqrt (p x) - Real.sqrt (q x)
  let g (x : Ω) := Real.sqrt (p x) + Real.sqrt (q x)
  have hsq : ∑ x ∈ S, f x ^ 2 ≤ relativeEntropy S p q := by
    calc
      _ ≤ ∑ x ∈ S, (p x * Real.log (p x / q x) - p x + q x) :=
        sum_le_sum fun x hx => sqrt_gap_le_entropy_term (p x) (q x) (hp x hx) (hq x hx) (hs x hx)
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, hp₁, hq₁, sub_add_cancel, relativeEntropy]
  have hf : ∑ x ∈ B, f x ^ 2 ≤ relativeEntropy S p q :=
    (sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => sq_nonneg _).trans hsq
  have he : 0 ≤ relativeEntropy S p q :=
    (sum_nonneg fun x (_ : x ∈ B) => sq_nonneg (f x)).trans hf
  have hg : ∑ x ∈ B, g x ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ x ∈ S, g x ^ 2 := sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => sq_nonneg _
      _ ≤ ∑ x ∈ S, 2 * (p x + q x) := by
        apply sum_le_sum
        intro x hx
        dsimp [g]
        nlinarith only [Real.sq_sqrt (hp x hx), Real.sq_sqrt (hq x hx),
          sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x))]
      _ = _ := by rw [← mul_sum, sum_add_distrib, hp₁, hq₁]; norm_num
  have hfg : (∑ x ∈ B, p x) - ∑ x ∈ B, q x = ∑ x ∈ B, f x * g x := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x hx
    dsimp [f, g]
    nlinarith only [Real.sq_sqrt (hp x (hB hx)), Real.sq_sqrt (hq x (hB hx))]
  have hC := (sum_mul_sq_le_sq_mul_sq B f g).trans
    (mul_le_mul hf hg (sum_nonneg fun x (_ : x ∈ B) => sq_nonneg (g x)) he)
  rw [hfg]
  have hz : (0 : ℝ) ≤ 2 * Real.sqrt (relativeEntropy S p q) := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) hz).mp
  rw [sq_abs]
  nlinarith only [hC, Real.sq_sqrt he]

end WindowRanks
