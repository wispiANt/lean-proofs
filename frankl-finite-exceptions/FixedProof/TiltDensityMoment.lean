module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Slice
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import FixedProof.Greedy.Ratio
public import Joined.LastTools.Moments

@[expose] public section

open Finset
open scoped BigOperators

namespace Last.Greedy
open LastTools

/-- A weighted designation has bounded second moment when its centred
log-weights have a bounded exponential moment under the uniform law. -/
theorem density_second_of_logs {α : Type*} [DecidableEq α] (I : Finset α) {k : ℕ}
    (hk : k ≤ I.card) (w ℓ : α → ℝ) {μ C : ℝ}
    (log_weight : ∀ x ∈ I, w x = Real.exp (ℓ x + μ))
    (center : ∑ x ∈ I, ℓ x = 0) (cap : ∀ x ∈ I, |ℓ x| ≤ C) :
    smean I k (fun X => dens I w k X ^ 2) ≤
      Real.exp (4 * ((k : ℝ) / I.card * ∑ x ∈ I, ℓ x ^ 2) * Real.exp (2 * C)) := by
  let e := fun X : Finset α => Real.exp (∑ x ∈ X, ℓ x)
  let q := (I.card.choose k : ℝ) * Real.exp ((k : ℝ) * μ) / es I w k
  have wpos : ∀ x ∈ I, 0 < w x := fun x hx => (log_weight x hx).symm ▸ Real.exp_pos _
  have epos : 0 < es I w k := es_pos wpos hk
  have q0 : 0 ≤ q := by unfold q; positivity
  have density {X : Finset α} (hX : X ∈ powersetCard k I) : dens I w k X = q * e X := by
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hX
    unfold dens q e
    rw [prod_congr rfl (fun x hx => log_weight x (sub hx)), ← Real.exp_sum,
      sum_add_distrib, sum_const, nsmul_eq_mul, card, Real.exp_add]
    ring
  have nonempty := powersetCard_nonempty.mpr hk
  have lower : 1 ≤ smean I k e := by
    have := expect_le_expect (s := powersetCard k I) (f := fun X => 1 + ∑ x ∈ X, ℓ x)
      (g := e) (fun X _ => by
        have := Real.add_one_le_exp (∑ x ∈ X, ℓ x)
        simpa only [add_comm] using this)
    rw [expect_add_distrib, expect_const nonempty, ← smean, smean_linear hk, center,
      mul_zero, add_zero] at this
    exact this
  have mean1 : (𝔼 X ∈ powersetCard k I, dens I w k X) = 1 := by
    rw [lik_eq]
    unfold lik
    have choose0 : (I.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    field_simp
  have q1 : q ≤ 1 := by
    rw [expect_congr rfl (fun X hx => density hx), ← mul_expect, ← smean] at mean1
    calc
      q = q * 1 := (mul_one _).symm
      _ ≤ q * smean I k e := mul_le_mul_of_nonneg_left lower q0
      _ = _ := mean1
  calc
    _ ≤ smean I k (fun X => Real.exp (2 * ∑ x ∈ X, ℓ x)) := by
      unfold smean
      apply expect_le_expect
      intro X hX
      have power : (e X) ^ 2 = Real.exp (2 * ∑ x ∈ X, ℓ x) := by
        change Real.exp (∑ x ∈ X, ℓ x) ^ 2 = _
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [density hX, ← power]
      exact pow_le_pow_left₀ (mul_nonneg q0 (Real.exp_pos _).le)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right q1 (Real.exp_pos (∑ x ∈ X, ℓ x)).le) 2
    _ ≤ _ := by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        using smean_exp_linear hk center cap 2

end Last.Greedy
