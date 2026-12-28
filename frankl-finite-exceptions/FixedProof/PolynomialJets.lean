module

public import FixedProof.MaskGrowth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

open Finset
open scoped ContDiff

namespace Nonlinear

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common polynomial bound over a parameterized collection, through
the chosen number of derivatives. -/
def SpatialBound (N : ℕ) (F : I → E → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (F i)) ∧
    ∃ d C, 0 ≤ C ∧
      ∀ i k, k ≤ N → ∀ x, ‖iteratedFDeriv ℝ k (F i) x‖ ≤ C * (1 + ‖x‖) ^ d

theorem SpatialBound.of_temperate {F : E → ℝ} (hF : Function.HasTemperateGrowth F) (N : ℕ) :
    SpatialBound (I := I) N (fun _ => F) := by
  obtain ⟨d,C,hC,h⟩ := hF.norm_iteratedFDeriv_le_uniform N
  exact ⟨fun _ => hF.1, d, C, hC, fun _ k hk x => h k hk x⟩

theorem SpatialBound.mul {N : ℕ} {F G : I → E → ℝ}
    (hF : SpatialBound N F) (hG : SpatialBound N G) :
    SpatialBound N (fun i x => F i x * G i x) := by
  obtain ⟨sF,d,C,hC,HB⟩ := hF
  obtain ⟨sG,e,D,hD,HG⟩ := hG
  refine ⟨fun i => (sF i).mul (sG i), d + e, (2 : ℝ) ^ N * C * D, by positivity, ?_⟩
  intro i k hk x
  let R := 1 + ‖x‖
  have R0 : 0 ≤ R := by dsimp [R]; positivity
  have c2 : (2 : ℝ) ^ k ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hk
  calc
    _ ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (F i) x‖ * ‖iteratedFDeriv ℝ (k - j) (G i) x‖ :=
      norm_iteratedFDeriv_mul_le (sF i) (sG i) x (by simp)
    _ ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (C * R ^ d) * (D * R ^ e) := by
      apply sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (HB i j (hjk.trans hk) x) (by positivity))
        (HG i (k - j) ((Nat.sub_le _ _).trans hk) x) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ k * C * D * R ^ (d + e) := by
      have choose : (∑ j ∈ range (k + 1), (k.choose j : ℝ)) = (2 : ℝ) ^ k := by
        simpa [one_add_one_eq_two] using (add_pow (1 : ℝ) 1 k).symm
      simp_rw [mul_assoc]
      rw [← sum_mul, choose, pow_add]
      ring
    _ ≤ _ := by gcongr

theorem SpatialBound.add {N : ℕ} {F G : I → E → ℝ}
    (hF : SpatialBound N F) (hG : SpatialBound N G) :
    SpatialBound N (fun i x => F i x + G i x) := by
  obtain ⟨sF,d,C,hC,HB⟩ := hF
  obtain ⟨sG,e,D,hD,HG⟩ := hG
  refine ⟨fun i => (sF i).add (sG i), max d e, C + D, by positivity, ?_⟩
  intro i k hk x
  have R1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  change ‖iteratedFDeriv ℝ k (F i + G i) x‖ ≤ _
  rw [iteratedFDeriv_add_apply ((sF i).contDiffAt.of_le (by simp))
    ((sG i).contDiffAt.of_le (by simp))]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ C * (1 + ‖x‖) ^ d + D * (1 + ‖x‖) ^ e := add_le_add (HB i k hk x) (HG i k hk x)
    _ ≤ (C + D) * (1 + ‖x‖) ^ max d e := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ R1 (le_max_left _ _)) hC)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ R1 (le_max_right _ _)) hD)

end Nonlinear
