module

public import Mathlib.Analysis.Real.Sqrt
public import Joined.PartitionProductDeviation
public import Joined.PartitionProductLinear

@[expose] public section

open Finset WindowCompare LastStretch

namespace WindowRanks

open Classical in
/-- Quantitative exceptional probability for one completion test after
deleting independently sampled rows from the two parts. -/
theorem boundary_deletion_deviation {V W : Finset ℕ} {a b c d : ℕ} {s γ : ℝ}
    (hab : a+b ≤ V.card) (ha : a < V.card) (hcd : c+d ≤ W.card) (hc : c < W.card)
    (hVr : s^2*(a*b) ≤ (V.card-a)*(V.card-b))
    (hWr : s^2*(c*d) ≤ (W.card-c)*(W.card-d))
    (hs : 0 < s) (hγ : 0 < γ) (F : Finset ℕ → Finset ℕ → ℝ)
    (hF₀ : ∀ A C, 0 ≤ F A C) (hF₁ : ∀ A C, F A C ≤ 1) :
    let μ := partitionMean V W a c F
    partitionMean V W b d (fun B D =>
      if 16/(s*Real.sqrt γ) < |partitionMean (V \ B) (W \ D) a c F - μ| then 1 else 0) ≤ γ/64 := by
  classical
  intro μ
  let z (B D : Finset ℕ) := partitionMean (V \ B) (W \ D) a c F - μ
  let u := 16/(s*Real.sqrt γ)
  have hμ : μ ≤ 1 := avg_le (by omega) (fun A _ _ => avg_le (by omega) (fun C _ _ => hF₁ A C))
  have hu : 0 < u := by dsimp [u]; positivity
  have hnorm := (partition_product_deviation hab ha hcd hc hVr hWr F hF₀ hF₁).trans
    (mul_le_mul_of_nonneg_left hμ (by norm_num : (0 : ℝ) ≤ 4))
  rw [mul_one] at hnorm
  change s^2*partitionMean V W b d (fun B D => z B D ^ 2) ≤ 4 at hnorm
  have hPoint (B D : Finset ℕ) : (if u < |z B D| then (1 : ℝ) else 0) ≤ z B D^2/(u^2) := by
    split_ifs with H
    · apply (le_div_iff₀ (by positivity)).mpr
      simpa [sq_abs] using pow_le_pow_left₀ hu.le H.le 2
    · positivity
  refine (partitionMean_mono hPoint).trans ?_
  simp_rw [div_eq_mul_inv _ (u^2),mul_comm _ ((u^2)⁻¹),partitionMean_mul]
  rw [mul_comm,← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < u^2)).mpr
  have hEq : γ/64 * u^2 = 4/s^2 := by
    dsimp [u]
    rw [div_pow,mul_pow,Real.sq_sqrt hγ.le]
    field_simp
    ring
  rw [hEq]
  exact (le_div_iff₀ (by positivity : 0 < s^2)).mpr (by rwa [mul_comm])

end WindowRanks
