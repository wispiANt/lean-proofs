module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

/-- Conditional absolute error of a passing bit, given an aggregate
whose trial succeeds with probability p. -/
theorem bernoulli_absolute_error {Ω : Type*} [DecidableEq Ω] (S : Finset Ω)
    (w : Ω → ℝ) (pass : Ω → Bool) (hw : ∑ x ∈ S, w x = 1)
    (p : ℝ) (hp : p = ∑ x ∈ S.filter (fun x => pass x = true), w x)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∑ x ∈ S, w x * |p - (if pass x then 1 else 0)|) = 2 * p * (1-p) := by
  have ht (x : Ω) :
      w x * |p - (if pass x then 1 else 0)| =
        (if pass x then w x * (1-p) else w x * p) := by
    cases H : pass x
    · simp [H, abs_of_nonneg hp₀]
    · simp [H, abs_of_nonpos (show p-1 ≤ 0 by linarith)]
  have hn : (∑ x ∈ S.filter (fun x => ¬ pass x = true), w x) = 1-p := by
    have he : S \ S.filter (fun x => pass x = true) = S.filter (fun x => ¬ pass x = true) := by
      ext x
      simp only [mem_sdiff, mem_filter]
      tauto
    have h := sum_sdiff (f := w) (filter_subset (fun x => pass x = true) S)
    rw [he, ← hp, hw] at h
    linarith
  simp_rw [ht]
  rw [sum_ite, ← sum_mul, ← sum_mul, ← hp, hn]
  ring

/-- The inequality at the first stopping rank in §24.3(1). The
Cauchy–Schwarz term includes the number of ordered pairs of ranks. -/
theorem first_stop_error_budget {Ω : Type*} (S : Finset Ω) (e d : Ω → ℝ)
    (C P M G : ℝ) (hC : 0 ≤ C) (hP : 0 < P) (hM : 0 ≤ M) (hG : 0 ≤ G)
    (he : ∀ x ∈ S, 0 ≤ e x)
    (hcard : (S.card : ℝ) ≤ (C*M)^2)
    (hpoint : ∀ x ∈ S, e x ≤ d x + Real.sqrt (e x) / P)
    (hTrial : ∑ x ∈ S, d x ≤ 2*G) :
    ∑ x ∈ S, e x ≤ 4*G + (C*M/P)^2 := by
  let E := ∑ x ∈ S, e x
  let Z := ∑ x ∈ S, Real.sqrt (e x)
  have hE : 0 ≤ E := sum_nonneg he
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hZ₁ : Z ≤ C*M * Real.sqrt E := by
    have hc := sum_mul_sq_le_sq_mul_sq S (fun x => Real.sqrt (e x)) (fun _ => (1 : ℝ))
    have hsq : (∑ x ∈ S, Real.sqrt (e x)^2) = E := sum_congr rfl fun x hx => Real.sq_sqrt (he x hx)
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at hc
    rw [hsq] at hc
    change Z^2 ≤ E * S.card at hc
    apply (sq_le_sq₀ hZ (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hE, mul_comm ((C*M)^2)]
    exact hc.trans (mul_le_mul_of_nonneg_left hcard hE)
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib, ← sum_div] at hsum
  have h := add_le_add hTrial (div_le_div_of_nonneg_right hZ₁ hP.le)
  have hE' : E ≤ 2*G + C*M/P * Real.sqrt E := by
    have hh := hsum.trans h
    calc
      _ ≤ 2*G + (C*M * Real.sqrt E)/P := hh
      _ = _ := by ring
  nlinarith only [hE', Real.sq_sqrt hE, sq_nonneg (C*M/P - Real.sqrt E)]

end WindowRanks
