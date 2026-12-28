module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Topology
namespace WindowMerge

theorem relative_window_small (C R : ℝ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ s : ℝ, |s| ≤ R*Real.sqrt (Real.log (1/τ)) →
      100000000*(C*(1+|s|))^28*τ ≤ 1 := by
  let p : ℝ := 1/14
  have hp : 0 < p := by unfold p; norm_num
  have hz : Tendsto (fun x : ℝ => x^p) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hl := tendsto_log_mul_rpow_nhdsGT_zero hp
  have he : Tendsto (fun x : ℝ => 100000000*C^28*
      (2*(x^p-R^2*(Real.log x*x^p)))^14) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((hz.sub (hl.const_mul (R^2))).const_mul 2).pow 14).const_mul
      (100000000*C^28))
  filter_upwards [eventually_mem_nhdsWithin,he.eventually (gt_mem_nhds zero_lt_one),
    (show ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 from
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)] with τ hτ hu ht
  have ht₀ : 0 < τ := hτ
  intro s hs
  have hx := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [mul_pow,Real.sq_sqrt (Real.log_nonneg ((le_div_iff₀ ht₀).mpr (by linarith))),
    one_div,Real.log_inv] at hx
  have hb : (1+|s|)^2 ≤ 2*(1-R^2*Real.log τ) := by nlinarith [sq_nonneg (1-|s|)]
  have hpow := pow_le_pow_left₀ (sq_nonneg _) hb 14
  rw [← pow_mul] at hpow
  have heq : (τ^p)^14 = τ := by
    rw [← Real.rpow_mul_natCast ht₀.le,show p*(14:ℕ) = 1 by unfold p; norm_num,Real.rpow_one]
  rw [mul_pow C]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C^28))
    (by norm_num : (0:ℝ) ≤ 100000000)) ht₀.le).trans ?_
  change 100000000*C^28*(2*(τ^p-R^2*(Real.log τ*τ^p)))^14 < 1 at hu
  rw [show 2*(τ^p-R^2*(Real.log τ*τ^p)) = 2*(1-R^2*Real.log τ)*τ^p by ring,
    mul_pow (2*(1-R^2*Real.log τ)),heq] at hu
  exact le_trans (le_of_eq (by ring)) hu.le

theorem relative_window_tail {Ω : Type*} [Fintype Ω] (μ F : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (C B τ : ℝ) (q : ℕ) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hsmall : B^28*τ ≤ 1)
    (hm : (∑ x, μ x*|F x-1|^(2*q)) ≤ C*(B^14*τ)^(2*q)) :
    (∑ x, μ x*(if F x < 1/2 ∨ 2 < F x then 1 else 0)) ≤ C*4^q*τ^q := by
  have h (x : Ω) : (if F x < 1/2 ∨ 2 < F x then (1:ℝ) else 0) ≤ 4^q*|F x-1|^(2*q) := by
    rw [pow_mul,← mul_pow]
    split
    · next hx =>
      have hu : 1/2 ≤ |F x-1| := by
        rcases hx with hx|hx <;> linarith [le_abs_self (F x-1),neg_le_abs (F x-1)]
      exact one_le_pow₀ (by nlinarith)
    · positivity
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hμ x)).trans ?_
  simp_rw [mul_left_comm (μ _) ((4:ℝ)^q),← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  rw [pow_mul,show (B^14*τ)^2 = (B^28*τ)*τ by ring,mul_left_comm,← mul_assoc C]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left hτ hsmall) q) (by positivity)
end WindowMerge
