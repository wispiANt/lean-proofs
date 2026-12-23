module

public import YS.General
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # The lower bound `c* > 0.539`

`E cos (T Δ)` is nonnegative for a difference `Δ` of two independent samples. The constraints give
upper and lower bounds for `P(|Δ| > a)`, and `T = 4.49` gives a contradiction for `c ≤ 0.539`. -/

namespace YusterSharp

open Finset Real MeasureTheory
open scoped Classical

section
variable {S : Type} [Fintype S] (φ p : S → ℝ)

/-- `P(|Δ| > a)`. -/
noncomputable def tail (a : ℝ) : ℝ :=
  ∑ s, ∑ t, p s * p t * if a < |φ t - φ s| then 1 else 0

lemma tail_eq (h1 : ∑ s, p s = 1) {a : ℝ} (ha : 0 ≤ a) : tail φ p a = 2 * (1 - lowProb φ p a) := by
  have e1 : 1 - lowProb φ p a = ∑ s, ∑ t, p s * p t * if a < φ t - φ s then 1 else 0 := by
    have : (1 : ℝ) = ∑ s, ∑ t, p s * p t := by rw [← sum_mul_sum, h1, one_mul]
    rw [lowProb]
    nth_rw 1 [this]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : φ t - φ s ≤ a
    · simp [h, h.not_gt]
    · simp [h, not_le.1 h]
  have e2 : 1 - lowProb φ p a = ∑ s, ∑ t, p s * p t * if a < φ s - φ t then 1 else 0 := by
    rw [e1, sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [mul_comm (p t)]
  rw [two_mul]
  nth_rw 1 [e1]
  rw [e2, tail, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_add]
  congr 1
  rcases le_total 0 (φ t - φ s) with h | h
  · have : ¬ a < φ s - φ t := by linarith
    simp [abs_of_nonneg h, this]
  · have h2 : ¬ a < φ t - φ s := by linarith
    simp only [abs_of_nonpos h, neg_sub, h2, ite_false, zero_add]

lemma tail_le (h0 : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1) {a : ℝ} (ha : 0 ≤ a) :
    tail φ p a ≤ 2 * lowProb φ p (-a) := by
  rw [tail_eq φ p h1 ha]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have : (1 : ℝ) = ∑ s, ∑ t, p s * p t := by rw [← sum_mul_sum, h1, one_mul]
  have h2 : lowProb φ p (-a) = ∑ s, ∑ t, p t * p s * if φ s - φ t ≤ -a then 1 else 0 := sum_comm
  rw [this, h2, lowProb, ← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  have h3 := mul_nonneg (h0 s) (h0 t)
  by_cases h : φ t - φ s ≤ a
  · simp only [h, ite_true, mul_one, sub_self]
    exact mul_nonneg (mul_nonneg (h0 _) (h0 _)) (by split_ifs <;> norm_num)
  · have h4 : φ s - φ t ≤ -a := by linarith
    simp [h, h4, mul_comm]

lemma cos_nonneg (T : ℝ) : 0 ≤ ∑ s, ∑ t, p s * p t * cos (T * |φ t - φ s|) := by
  have h : ∑ s, ∑ t, p s * p t * cos (T * |φ t - φ s|) =
      (∑ s, p s * cos (T * φ s)) ^ 2 + (∑ s, p s * sin (T * φ s)) ^ 2 := by
    rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    have : cos (T * |φ t - φ s|) = cos (T * φ t - T * φ s) := by
      rcases abs_cases (φ t - φ s) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, mul_sub]
      · rw [h, mul_neg, cos_neg, mul_sub]
    rw [this, cos_sub]
    ring
  rw [h]; positivity

end

lemma step_integrable (g : ℝ → ℝ) (hg : Continuous g) (D a b : ℝ) :
    IntervalIntegrable (fun x => g x * if x < D then 1 else 0) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ hg.continuousOn
  refine Antitone.intervalIntegrable fun x y hxy => ?_
  by_cases h : y < D
  · simp [h, hxy.trans_lt h]
  · simp only [h, ite_false]; split_ifs <;> norm_num

lemma isum {J : Type} [Fintype J] {f : J → ℝ → ℝ} {a b : ℝ}
    (h : ∀ j, IntervalIntegrable (f j) volume a b) :
    IntervalIntegrable (fun x => ∑ j, f j x) volume a b := by
  have := IntervalIntegrable.sum univ fun j _ => h j
  rwa [Finset.sum_fn] at this

lemma integral_step (T : ℝ) {D : ℝ} (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    ∫ x in (0 : ℝ)..1, T * sin (T * x) * (if x < D then 1 else 0) = 1 - cos (T * D) := by
  have hg : Continuous fun x => T * sin (T * x) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (step_integrable _ hg D 0 D)
    (step_integrable _ hg D D 1)]
  have e1 : ∫ x in (0 : ℝ)..D, T * sin (T * x) * (if x < D then 1 else 0) =
      ∫ x in (0 : ℝ)..D, T * sin (T * x) := by
    refine intervalIntegral.integral_congr_uIoo fun x hx => ?_
    rw [Set.uIoo_of_le h0] at hx
    simp [hx.2]
  have e2 : ∫ x in D..1, T * sin (T * x) * (if x < D then 1 else 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_]
    · simp
    · rw [Set.uIcc_of_le h1] at hx
      simp [not_lt.2 hx.1]
  have hd : ∀ x ∈ Set.uIcc 0 D, HasDerivAt (fun x => -cos (T * x)) (T * sin (T * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x => T * x) T x := by simpa using (hasDerivAt_id x).const_mul T
    exact h1.cos.neg.congr_deriv (by ring)
  rw [e1, e2, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable _ _)]
  simp; ring

lemma integral_linear {T : ℝ} (hT : T ≠ 0) (A B a b : ℝ) :
    ∫ x in a..b, T * sin (T * x) * (A + B * x) =
      (-cos (T * b) * (A + B * b) + B / T * sin (T * b)) -
        (-cos (T * a) * (A + B * a) + B / T * sin (T * a)) := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun x => -cos (T * x) * (A + B * x) + B / T * sin (T * x))
      (T * sin (T * x) * (A + B * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x => T * x) T x := by simpa using (hasDerivAt_id x).const_mul T
    have h2 : HasDerivAt (fun x => A + B * x) B x := by
      simpa using ((hasDerivAt_id x).const_mul B).const_add A
    have h3 := (h1.cos.neg.mul h2).add (h1.sin.const_mul (B / T))
    refine (h3.congr_deriv ?_)
    simp only [Pi.neg_apply]
    field_simp
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The Fourier inequality for a frequency `T` between `π` and `2π`. -/
theorem fourier_le {c : ℝ} (h : AdmFin c) {T : ℝ} (hT : π ≤ T) (hT2 : T ≤ 2 * π) :
    4 - 6 * c - 2 * c / T * sin T ≤ 1 := by
  obtain ⟨I, S, _, _, q, p, φ, hq0, hq1, hp0, hp1, hφ, h⟩ := h
  have hT0 : 0 < T := pi_pos.trans_le hT
  let F : ℝ → ℝ := fun a => ∑ i, q i * tail φ (p i) a
  have hlow : ∀ a, 0 ≤ a → 2 - 2 * c * (1 + a) ≤ F a := by
    intro a ha
    have h2 := h a (by linarith)
    have h3 : F a = 2 - 2 * ∑ i, q i * lowProb φ (p i) a := by
      have : ∀ i, q i * tail φ (p i) a = 2 * q i - 2 * (q i * lowProb φ (p i) a) := fun i => by
        rw [tail_eq φ _ (hp1 i) ha]; ring
      simp only [F, this, sum_sub_distrib, ← mul_sum, hq1, mul_one]
    rw [h3]; linarith
  have hup : ∀ a, 0 ≤ a → a ≤ 1 → F a ≤ 2 * c * (1 - a) := by
    intro a ha ha1
    have h2 := h (-a) (by linarith)
    calc F a ≤ ∑ i, q i * (2 * lowProb φ (p i) (-a)) := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (tail_le φ _ (hp0 i) (hp1 i) ha) (hq0 i)
      _ = 2 * ∑ i, q i * lowProb φ (p i) (-a) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := by linarith
  have hg : Continuous fun x => T * sin (T * x) := by fun_prop
  have hFe : ∀ x, T * sin (T * x) * F x = ∑ i, ∑ s, ∑ t, q i * (p i s * p i t) *
      (T * sin (T * x) * if x < |φ t - φ s| then 1 else 0) := by
    intro x
    simp only [F, tail, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have hint : ∀ a b, IntervalIntegrable (fun x => T * sin (T * x) * F x) volume a b := by
    intro a b
    simp only [hFe]
    exact isum fun i => isum fun s =>
      isum fun t => (step_integrable _ hg _ a b).const_mul _
  have htot : ∫ x in (0 : ℝ)..1, T * sin (T * x) * F x ≤ 1 := by
    simp only [hFe]
    rw [intervalIntegral.integral_finsetSum fun i _ => isum fun s =>
      isum fun t => (step_integrable _ hg _ _ _).const_mul _]
    have h2 : ∀ i, ∫ x in (0 : ℝ)..1, ∑ s, ∑ t, q i * (p i s * p i t) *
        (T * sin (T * x) * if x < |φ t - φ s| then 1 else 0) ≤ q i := by
      intro i
      rw [intervalIntegral.integral_finsetSum fun s _ =>
        isum fun t => (step_integrable _ hg _ _ _).const_mul _]
      have h3 : ∀ s, ∫ x in (0 : ℝ)..1, ∑ t, q i * (p i s * p i t) *
          (T * sin (T * x) * if x < |φ t - φ s| then 1 else 0) =
          ∑ t, (q i * (p i s * p i t) - q i * (p i s * p i t * cos (T * |φ t - φ s|))) := by
        intro s
        rw [intervalIntegral.integral_finsetSum fun t _ =>
          (step_integrable _ hg _ _ _).const_mul _]
        refine sum_congr rfl fun t _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_step T (abs_nonneg _)]
        · ring
        · have := (hφ s).1; have := (hφ s).2; have := (hφ t).1; have := (hφ t).2
          rw [abs_le]; constructor <;> linarith
      simp only [h3, sum_sub_distrib, ← mul_sum]
      rw [← sum_mul, hp1, one_mul, mul_one]
      linarith [mul_nonneg (hq0 i) (cos_nonneg φ (p i) T)]
    exact (sum_le_sum fun i _ => h2 i).trans hq1.le
  have hb0 : 0 ≤ π / T := by positivity
  have hb1 : π / T ≤ 1 := by rw [div_le_one hT0]; exact hT
  have hTb : T * (π / T) = π := by field_simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (π / T)) (hint (π / T) 1)] at htot
  have i1 : ∫ x in (0 : ℝ)..(π / T), T * sin (T * x) * ((2 - 2 * c) + (-(2 * c)) * x) ≤
      ∫ x in (0 : ℝ)..(π / T), T * sin (T * x) * F x := by
    refine intervalIntegral.integral_mono_on hb0
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hint _ _) fun x hx => ?_
    refine mul_le_mul_of_nonneg_left (by linarith [hlow x hx.1]) (mul_nonneg hT0.le ?_)
    refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hT0.le hx.1) ?_
    rw [← hTb]; exact mul_le_mul_of_nonneg_left hx.2 hT0.le
  have i2 : ∫ x in (π / T)..1, T * sin (T * x) * (2 * c + (-(2 * c)) * x) ≤
      ∫ x in (π / T)..1, T * sin (T * x) * F x := by
    refine intervalIntegral.integral_mono_on hb1
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hint _ _) fun x hx => ?_
    refine mul_le_mul_of_nonpos_left (by linarith [hup x (hb0.trans hx.1) hx.2])
      (mul_nonpos_of_nonneg_of_nonpos hT0.le ?_)
    have h2 : π ≤ T * x := by rw [← hTb]; exact mul_le_mul_of_nonneg_left hx.1 hT0.le
    have h3 : T * x ≤ 2 * π := (mul_le_of_le_one_right hT0.le hx.2).trans hT2
    have h4 := sin_nonneg_of_nonneg_of_le_pi (x := T * x - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at h4
    linarith
  rw [integral_linear hT0.ne'] at i1 i2
  rw [hTb] at i1 i2
  simp only [cos_pi, sin_pi, mul_zero, cos_zero, sin_zero, mul_one] at i1 i2
  have e : 2 * c / T * sin T = - (-(2 * c) / T * sin T) := by ring
  rw [e]
  linarith

/-- **Lower bound for `c*`.** -/
theorem lt_cStar : 0.539 < cStar := by
  have key : ∀ c, AdmFin c → 0.53901 ≤ c := by
    intro c hc
    have p1 := pi_gt_d4
    have p2 := pi_lt_d4
    have h1 := fourier_le hc (T := 4.49) (by linarith) (by linarith)
    have h2 : -sin 4.49 = cos (3 * π / 2 - 4.49) := by
      rw [show 3 * π / 2 - 4.49 = (π / 2 - 4.49) + π by ring, cos_add_pi, cos_pi_div_two_sub]
    have h3 := one_sub_sq_div_two_le_cos (x := 3 * π / 2 - 4.49)
    have h4 : (3 * π / 2 - 4.49) ^ 2 ≤ 0.2224 ^ 2 := by
      refine pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h5 : sin 4.49 ≤ -0.97526 := by
      rw [← h2] at h3
      norm_num at h3 h4 ⊢
      linarith
    by_contra hcon
    push Not at hcon
    have hc0 : 0 ≤ c := by linarith [hc.admissible.half_le]
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * c / 4.49 by positivity)
    norm_num at h1 h6 hcon
    linarith
  by_contra hcon
  push Not at hcon
  have := key 0.539005 (admFin_of_lt (hcon.trans_lt (by norm_num)))
  norm_num at this

end YusterSharp
