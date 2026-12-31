module
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Averaging the frozen-table estimate and preserving the compression invariant. -/
public section
namespace AsymmetricCovering
open Finset

/-- Finite randomness may have arbitrary nonnegative masses. The score already
averages over source words. The error allowance includes all frozen losses. -/
theorem compression_average {Ω : Type} [Fintype Ω] (p frozen score : Ω → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (τ σ α J T L err C : ℝ) (hTL : 0 ≤ T * L)
    (counts : (τ - err) * (J * T * L) ≤ ∑ z, p z * frozen z)
    (loss : ∑ z, p z * (frozen z - score z) ≤ T * L * C)
    (budget : err * J + C ≤ σ * α * J) :
    ∃ z, (τ - σ * α) * (J * T * L) ≤ score z := by
  have h : (τ - σ * α) * (J * T * L) ≤ ∑ z, p z * score z := by
    simp_rw [mul_sub] at loss
    rw [sum_sub_distrib] at loss
    linarith [mul_le_mul_of_nonneg_right budget hTL]
  by_contra! hb
  have hw : ∃ z, 0 < p z := by
    by_contra! hn
    have hz := sum_nonpos (s := univ) (fun z _ => hn z)
    linarith
  obtain ⟨z,hz⟩ := hw
  have ht : ∑ z, p z * score z < ∑ z, p z * ((τ - σ * α) * (J * T * L)) := by
    apply sum_lt_sum
    · exact fun w _ => mul_le_mul_of_nonneg_left (hb w).le (hp w)
    · exact ⟨z,mem_univ _,mul_lt_mul_of_pos_left (hb z) hz⟩
  rw [← sum_mul,hs,one_mul] at ht
  exact h.not_gt ht

theorem preserve_yield (a d σ α J J' T L τ u : ℝ)
    (hs : 0 ≤ σ * T * L) (hj : 0 ≤ J) (compress : J' ≤ (1-α)*J)
    (start : a*d + σ*T*L ≤ τ*T*L)
    (bound : (τ - σ * α) * (J * T * L) ≤ u) :
    a*(J*d) + σ*T*(J'*L) ≤ u := by
  linarith [mul_le_mul_of_nonneg_left compress hs, mul_le_mul_of_nonneg_left start hj]

end AsymmetricCovering
