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
public import FixedProof.Last.Proj
public import FixedProof.Last.CrossAvg
public import Joined.LastTools.Moments

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

variable {n m : ℕ}

private theorem eighth_add_le (x y : ℝ) : (x + y) ^ 8 ≤ 256 * (x ^ 8 + y ^ 8) := by
  let z := max |x| |y|
  have z0 : 0 ≤ z := (abs_nonneg x).trans (le_max_left _ _)
  have hz : |x + y| ≤ 2 * z := (abs_add_le _ _).trans (by
    have a : |x| ≤ z := le_max_left _ _
    have b : |y| ≤ z := le_max_right _ _
    linarith)
  have h := pow_le_pow_left₀ (abs_nonneg _) hz 8
  have e8 (u : ℝ) : |u| ^ 8 = u ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, sq_abs, ← pow_mul]
  rw [e8, mul_pow] at h
  refine h.trans ?_
  dsimp [z]
  rcases le_total |x| |y| with hxy | hyx
  · rw [max_eq_right hxy, e8]; nlinarith [show 0 ≤ x ^ 8 by positivity]
  · rw [max_eq_left hyx, e8]; nlinarith [show 0 ≤ y ^ 8 by positivity]

/-- The eighth moment of a true zero-rank score on a uniform chain. -/
theorem avg_lin_eighth {c : Fin n → ℝ} (hc : Centred m c) (X : Finset (Fin n)) :
    avg n m (fun σ => lin c (σ • X) ^ 8) ≤
      1024 * LastTools.momC 8 * normSq c ^ 4 := by
  have N0 : 0 ≤ normSq c := by unfold normSq; positivity
  have side {I Z : Finset (Fin n)} (hI : IsSide n m I) (hZ : Z ⊆ I)
      (center : lin c I = 0) :
      avg n m (fun σ => lin c (σ • Z) ^ 8) ≤ 2 * LastTools.momC 8 * normSq c ^ 4 := by
    rw [avg_side hI hZ (fun Z => lin c Z ^ 8)]
    have h := LastTools.smean_abs_rpow_le_norm (card_le_card hZ) center
      (s := ((8 : ℕ) : ℝ)) (by norm_num)
    simp only [Real.rpow_natCast] at h
    have e (u : ℝ) : |u| ^ 8 = u ^ 8 := by
      rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, sq_abs, ← pow_mul]
    simp only [e] at h
    have n1 : 0 ≤ ∑ x ∈ I, c x ^ 2 := by positivity
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt n1] at h
    have sub : (∑ x ∈ I, c x ^ 2) ≤ normSq c :=
      sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n1 sub 4)
      (mul_nonneg (by norm_num) (LastTools.momC_pos 8).le))
  have a := side (.inl rfl) (Z := X ∩ inside n m) inter_subset_right hc.1
  have b := side (.inr rfl) (Z := X \ inside n m)
    (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2) hc.2
  calc
    _ ≤ avg n m (fun σ => 256 * (lin c (σ • (X ∩ inside n m)) ^ 8 +
        lin c (σ • (X \ inside n m)) ^ 8)) := by
      apply avg_mono
      intro σ _
      rw [lin_split c σ X]
      exact eighth_add_le _ _
    _ = 256 * (avg n m (fun σ => lin c (σ • (X ∩ inside n m)) ^ 8) +
        avg n m (fun σ => lin c (σ • (X \ inside n m)) ^ 8)) := by
      rw [avg_mul, avg_add]
    _ ≤ _ := by linarith

theorem avg_true_eighth {d K : ℕ} {c : Fin n → ℝ} (hc : Centred m c) (m0 : 0 < m) :
    avg n m (fun σ => (lin c (chain m d σ K) / √m) ^ 8) ≤
      1024 * LastTools.momC 8 * (normSq c / m) ^ 4 := by
  have h := avg_lin_eighth hc (start n m d K)
  have P2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have P8 : √(m : ℝ) ^ 8 = (m : ℝ) ^ 4 := by rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, P2]
  have eq (σ : Equiv.Perm (Fin n)) :
      (lin c (chain m d σ K) / √m) ^ 8 =
        (1 / (m : ℝ) ^ 4) * lin c (σ • start n m d K) ^ 8 := by
    rw [div_pow, P8, chain_eq, one_div_mul_eq_div]
  simp_rw [eq]
  rw [avg_mul]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by rw [div_pow]; ring)

end Last
