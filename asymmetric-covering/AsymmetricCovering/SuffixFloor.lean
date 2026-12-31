module
public import AsymmetricCovering.SuffixAverage
public import AsymmetricCovering.Limits
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace AsymmetricCovering
open Filter Topology
noncomputable section

def blockSize (m : ℕ) (δ : ℝ) (n : ℕ) := ⌊((1-δ)/m)*n⌋₊

theorem block_growth (m : ℕ) (hm : 0 < m) (δ : ℝ) (hu : δ < 1) :
    Tendsto (blockSize m δ) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos (sub_pos.mpr hu) (Nat.cast_pos.mpr hm)))

theorem block_ratio (m : ℕ) (hm : 0 < m) (δ : ℝ) (hu : δ < 1) :
    Tendsto (fun n : ℕ => ((m * blockSize m δ n : ℕ) : ℝ) / n) atTop (𝓝 (1-δ)) := by
  have h := (tendsto_nat_floor_div_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos (sub_pos.mpr hu)
      (Nat.cast_pos.mpr hm)))).const_mul (1-δ)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,blockSize,Nat.cast_mul]
  have ht := sub_pos.mpr hu
  field_simp

theorem suffix_length (m : ℕ) (hm : 0 < m) (δ : ℝ) (hd : 0 < δ) (hu : δ < 1) (n : ℕ) :
    ∃ k : ℕ, n = m * blockSize m δ n + k ∧ δ*n ≤ k := by
  have hu' := sub_pos.mpr hu
  have h : ((m * blockSize m δ n : ℕ) : ℝ) ≤ (1-δ)*n := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (m:ℝ) * (((1-δ)/m)*n) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
        (Nat.cast_nonneg _)
      _ = _ := by field_simp
  have hs : m * blockSize m δ n ≤ n := by
    exact_mod_cast (show ((m * blockSize m δ n : ℕ) : ℝ) ≤ n by
      linarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) n)])
  refine ⟨n-m*blockSize m δ n,(Nat.add_sub_of_le hs).symm,?_⟩
  rw [Nat.cast_sub hs]
  linarith

end
end AsymmetricCovering
