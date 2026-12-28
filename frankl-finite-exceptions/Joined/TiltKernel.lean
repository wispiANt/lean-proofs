module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace Diffuse

open Real

private theorem exp_mul_le_secant (s a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    Real.exp (s * a) ≤ 1 - a + a * Real.exp s := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
    (sub_nonneg.mpr ha₁) ha (sub_add_cancel 1 a)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  rwa [mul_comm a s] at h

private theorem exp_neg_mul_deficit (s a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    a * (1 - Real.exp (-s)) ≤ 1 - Real.exp (-(s * a)) := by
  have h := exp_mul_le_secant (-s) a ha ha₁
  rw [neg_mul] at h
  linarith

private theorem exp_mul_increment (s a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    Real.exp (s * a) - 1 ≤ a * (Real.exp s - 1) := by
  linarith [exp_mul_le_secant s a ha ha₁]

/-- The comparison at a positive tilt, for each possible conditioned
displacement between zero and its jump. -/
theorem positive_tilt_jump_bound (s w u : ℝ) (hs : 0 ≤ s) (hw : |w| ≤ 1)
    (hu₁ : u ≤ max 0 w) :
    (1 - Real.exp (-s)) * w ^ 2 * Real.exp (s * u) ≤ w * (Real.exp (s * w) - 1) := by
  have hdef : 0 ≤ 1 - Real.exp (-s) := by
    rw [sub_nonneg]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  by_cases hw₀ : 0 ≤ w
  · have hw₁ : w ≤ 1 := by rwa [abs_of_nonneg hw₀] at hw
    have huw : u ≤ w := by simpa [max_eq_right hw₀] using hu₁
    have hexp := exp_le_exp.mpr (mul_le_mul_of_nonneg_left huw hs)
    have h := exp_neg_mul_deficit s w hw₀ hw₁
    calc
      _ ≤ (1 - Real.exp (-s)) * w ^ 2 * Real.exp (s * w) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = w * Real.exp (s * w) * (w * (1 - Real.exp (-s))) := by ring
      _ ≤ w * Real.exp (s * w) * (1 - Real.exp (-(s * w))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [exp_neg]; field_simp
  · have hwn : w ≤ 0 := le_of_not_ge hw₀
    have hw₁ : -w ≤ 1 := by rwa [abs_of_nonpos hwn] at hw
    have hu : u ≤ 0 := by simpa [max_eq_left hwn] using hu₁
    have hexp : Real.exp (s * u) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hs hu)
    have h := exp_neg_mul_deficit s (-w) (by linarith) hw₁
    rw [mul_neg, neg_neg] at h
    calc
      _ ≤ ((1 - Real.exp (-s)) * w ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (-w) * ((-w) * (1 - Real.exp (-s))) := by ring
      _ ≤ (-w) * (1 - Real.exp (s * w)) := mul_le_mul_of_nonneg_left h (by linarith)
      _ = _ := by ring

/-- The comparison at a negative tilt, with the same conditioned
displacement bounds as above. -/
theorem negative_tilt_jump_bound (y w u : ℝ) (hy : 0 ≤ y) (hw : |w| ≤ 1)
    (hu₁ : u ≤ max 0 w) :
    w * (1 - Real.exp (-(y * w))) ≤ (Real.exp y - 1) * w ^ 2 * Real.exp (-(y * u)) := by
  have hinc : 0 ≤ Real.exp y - 1 := sub_nonneg.mpr (one_le_exp hy)
  by_cases hw₀ : 0 ≤ w
  · have hw₁ : w ≤ 1 := by rwa [abs_of_nonneg hw₀] at hw
    have huw : u ≤ w := by simpa [max_eq_right hw₀] using hu₁
    have hexp := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left huw hy))
    have h := exp_mul_increment y w hw₀ hw₁
    calc
      _ = w * Real.exp (-(y * w)) * (Real.exp (y * w) - 1) := by
        rw [exp_neg]; field_simp
      _ ≤ w * Real.exp (-(y * w)) * (w * (Real.exp y - 1)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = (Real.exp y - 1) * w ^ 2 * Real.exp (-(y * w)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  · have hwn : w ≤ 0 := le_of_not_ge hw₀
    have hw₁ : -w ≤ 1 := by rwa [abs_of_nonpos hwn] at hw
    have huw : u ≤ 0 := by simpa [max_eq_left hwn] using hu₁
    have hexp : 1 ≤ Real.exp (-(y * u)) :=
      one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hy huw))
    have h := exp_mul_increment y (-w) (by linarith) hw₁
    rw [mul_neg] at h
    calc
      _ = (-w) * (Real.exp (-(y * w)) - 1) := by ring
      _ ≤ (-w) * ((-w) * (Real.exp y - 1)) := mul_le_mul_of_nonneg_left h (by linarith)
      _ = (Real.exp y - 1) * w ^ 2 * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- The zero-jump Gaussian term obeys the two corresponding inequalities. -/
theorem gaussian_tilt_bounds (t : ℝ) : 1 - Real.exp (-t) ≤ t ∧ t ≤ Real.exp t - 1 := by
  constructor
  · linarith [add_one_le_exp (-t)]
  · linarith [add_one_le_exp t]

end Diffuse
