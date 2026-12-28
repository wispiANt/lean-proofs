module

public import Mathlib.Tactic
public import Joined.OverlapCube
public import Joined.OverlapInterpolate
public import Joined.OverlapWeightedNorm

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- Interpolation turns a fourth-moment estimate after multiplication by
(s) into the weaker loss (s^{-1/64}) at exponent (256/127). -/
theorem overlap_interpolated_gain {Ω : Type*} [Fintype Ω] (μ f : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) {s : ℝ} (hs : 0 < s)
    (h4 : s^4 * (∑ x, μ x * (f x)^4) ≤ (∑ x, μ x * (f x)^2)^2) :
    (∑ x, μ x * |f x| ^ (256/127 : ℝ)) ^ (127/256 : ℝ) ≤
      Real.sqrt (∑ x, μ x * (f x)^2) / s ^ (1/64 : ℝ) := by
  let A := ∑ x, μ x * (f x)^2
  let B := ∑ x, μ x * (f x)^4
  let C := ∑ x, μ x * |f x|^(256/127 : ℝ)
  have hA : 0 ≤ A := sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
  have hC : 0 ≤ C := sum_nonneg fun x _ => mul_nonneg (hμ x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hB : B ≤ A^2/s^4 := (le_div_iff₀ (pow_pos hs 4)).mpr (by simpa [mul_comm] using h4)
  change C^(127/256 : ℝ) ≤ _
  have hinterp := overlap_moment_interpolation μ f hμ
  change C ≤ A^(126/127 : ℝ) * B^(1/127 : ℝ) at hinterp
  have he : C ≤ A^(126/127 : ℝ) * (A^2/s^4)^(1/127 : ℝ) :=
    hinterp.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sum_nonneg fun x _ => mul_nonneg (hμ x) (by positivity)) hB
        (by norm_num)) (Real.rpow_nonneg hA _))
  refine (Real.rpow_le_rpow hC he (by norm_num : 0 ≤ (127/256 : ℝ))).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul hA, ← Real.rpow_mul (by positivity : 0 ≤ A^2/s^4)]
  have h₁ : (126/127 : ℝ)*(127/256) = 63/128 := by norm_num
  have h₂ : (1/127 : ℝ)*(127/256) = 1/256 := by norm_num
  rw [h₁,h₂,Real.div_rpow (sq_nonneg A) (pow_nonneg hs.le 4)]
  have h₃ : (A^2)^(1/256 : ℝ) = A^(1/128 : ℝ) := by
    rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA]
    congr 1
    norm_num
  have h₄ : (s^4)^(1/256 : ℝ) = s^(1/64 : ℝ) := by
    rw [← Real.rpow_natCast s 4, ← Real.rpow_mul hs.le]
    congr 1
    norm_num
  rw [h₃,h₄, ← mul_div_assoc,
    ← Real.rpow_add_of_nonneg hA (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  congr 2
  norm_num

/-- The higher moment bounds on a homogeneous refresh eigenspace, with a
loss exponential only in its degree and independent of the cube dimension. -/
theorem bit_cube_homogeneous_gain (a : ℝ) (ha : 1/16 ≤ a) (ha' : a ≤ 15/16)
    (n j : ℕ) (f : (Fin n → Bool) → ℝ)
    (he : ∀ x, (∑ y, bitCubeRefresh a (1/20) x y * f y) = (1/20 : ℝ)^j * f x) :
    weightedPNorm (bitCubeWeight a) (256/127) f ≤
      Real.sqrt (∑ x, bitCubeWeight a x * (f x)^2) /
        ((1/20 : ℝ)^j)^(1/64 : ℝ) := by
  let s := (1/20 : ℝ)^j
  have hμ (x : Fin n → Bool) : 0 ≤ bitCubeWeight a x := by
    apply prod_nonneg
    intro i _
    cases x i <;> simp [bernoulliWeight] <;> linarith
  have hfour := bit_cube_refresh_fourth a ha ha' n f
  simp only [he,mul_pow] at hfour
  have hsame : s^4 * (∑ x, bitCubeWeight a x * (f x)^4) =
      ∑ x, bitCubeWeight a x * (s^4 * (f x)^4) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have h := overlap_interpolated_gain (bitCubeWeight a) f hμ
    (show 0 < s by unfold s; positivity) (hsame.trans_le hfour)
  simpa [s, weightedPNorm, show (1 / (256 / 127) : ℝ) = 127 / 256 by norm_num] using h

end WindowSlices
