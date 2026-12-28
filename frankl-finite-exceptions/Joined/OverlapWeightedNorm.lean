module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- The (L^p) norm with explicit finite weights. -/
noncomputable def weightedPNorm {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (p : ℝ)
    (f : Ω → ℝ) : ℝ :=
  (∑ x, μ x * |f x|^p)^(1/p)

theorem weighted_pnorm_add {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) {p : ℝ} (hp : 1 ≤ p) (f g : Ω → ℝ) :
    weightedPNorm μ p (fun x => f x + g x) ≤
      weightedPNorm μ p f + weightedPNorm μ p g := by
  let w (x : Ω) := (μ x)^(1/p)
  have hp' : 0 < p := by linarith
  have hw (x : Ω) : 0 ≤ w x := Real.rpow_nonneg (hμ x) _
  have he (x : Ω) (a : ℝ) : |w x * a|^p = μ x * |a|^p := by
    rw [abs_mul,abs_of_nonneg (hw x),Real.mul_rpow (hw x) (abs_nonneg _)]
    unfold w
    rw [← Real.rpow_mul (hμ x), one_div_mul_cancel hp'.ne', Real.rpow_one]
  have h := Real.Lp_add_le (univ : Finset Ω) (fun x => w x * f x) (fun x => w x * g x) hp
  simp_rw [← mul_add, he] at h
  exact h

theorem weighted_pnorm_smul {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) {p : ℝ} (hp : 0 < p) (c : ℝ) (f : Ω → ℝ) :
    weightedPNorm μ p (fun x => c * f x) = |c| * weightedPNorm μ p f := by
  unfold weightedPNorm
  simp_rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  have he (x : Ω) : μ x * (|c|^p*|f x|^p) = |c|^p*(μ x*|f x|^p) := by ring
  simp_rw [he, ← mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
    (sum_nonneg fun x _ => mul_nonneg (hμ x) (Real.rpow_nonneg (abs_nonneg _) _)),
    ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem weighted_pnorm_sum {Ω ι : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) {p : ℝ} (hp : 1 ≤ p) (S : Finset ι) (f : ι → Ω → ℝ) :
    weightedPNorm μ p (fun x => ∑ i ∈ S, f i x) ≤ ∑ i ∈ S, weightedPNorm μ p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [weightedPNorm, Real.zero_rpow (by linarith : p ≠ 0)]
    exact (Real.zero_rpow (inv_ne_zero (by linarith : p ≠ 0))).le
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact (weighted_pnorm_add μ hμ hp _ _).trans (add_le_add le_rfl ih)

theorem geometric_derivative_sum_le (n : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    (∑ j ∈ range n, (j+1 : ℝ)*q^j) ≤ 1/(1-q)^2 := by
  have htel (k : ℕ) : (1-q) * (∑ j ∈ range k, (j+1 : ℝ)*q^j) =
      (∑ j ∈ range k, q^j) - (k : ℝ)*q^k := by
    induction k with
    | zero => simp
    | succ k IH =>
      rw [sum_range_succ, sum_range_succ, mul_add, IH, Nat.cast_succ, pow_succ]
      ring
  have hsum : (1-q) * (∑ j ∈ range n, q^j) = 1-q^n := by
    induction n with
    | zero => simp
    | succ n IH => rw [sum_range_succ, mul_add, IH, pow_succ]; ring
  have hd : 0 < 1-q := by linarith
  have hgoal : (1-q)^2 * (∑ j ∈ range n, (j+1 : ℝ)*q^j) ≤ 1 := by
    rw [sq,mul_assoc,htel,mul_sub,hsum]
    nlinarith only [pow_nonneg hq n, mul_nonneg hd.le
      (mul_nonneg (show (0:ℝ) ≤ n by positivity) (pow_nonneg hq n))]
  exact (le_div_iff₀ (sq_pos_of_pos hd)).mpr (by simpa [mul_comm] using hgoal)

end WindowSlices
