module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Joined.CappedMoments

@[expose] public section

/-! The deterministic mean correction in Step 3 of the price theorem. -/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace Diffuse

/-- If the moment image of the pointwise unit box has a directional witness
of size at least `c` in each unit direction, its dilation by `κ` contains
every vector of norm strictly less than `κ c`. -/
theorem price_mean_correction_finite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F] [CompleteSpace F]
    (T : Lp ℝ 2 μ →L[ℝ] F) (m : F) (c κ : ℝ) (hκ : 0 < κ)
    (hm : ‖m‖ < κ * c)
    (hdir : ∀ v : F, ‖v‖ = 1 → ∃ w : Lp ℝ 2 μ,
      (∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1) ∧ c ≤ inner ℝ v (T w)) :
    ∃ w : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1) ∧ κ • T w = m := by
  let K := (κ • T) '' {w | ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1}
  suffices m ∈ K by
    obtain ⟨w,hw,he⟩ := this
    exact ⟨w,hw,he⟩
  by_contra hdisj
  obtain ⟨hconv, hcomp⟩ := unit_box_moment_image μ (κ • T)
  obtain ⟨L,u,hL,hu⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hdisj
  let v : F := (InnerProductSpace.toDual ℝ F).symm L
  have hv (x : F) : inner ℝ v x = L x := InnerProductSpace.toDual_symm_apply
  have hzero : (0 : F) ∈ K := by
    refine ⟨0, ?_, by simp⟩
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := μ)] with x hx
    rw [show (0 : Lp ℝ 2 μ) x = 0 from hx]
    norm_num
  have hv₀ : v ≠ 0 := by
    intro hvz
    have hmz : L m = 0 := by rw [← hv, hvz, inner_zero_left]
    have hu₀ : 0 < u := by simpa using hL 0 hzero
    linarith
  have hvnorm := norm_pos_iff.mpr hv₀
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvnorm.le), inv_mul_cancel₀ hvnorm.ne']
  obtain ⟨w,hw,hwc⟩ := hdir e he
  have hwK : κ • T w ∈ K := ⟨w, hw, rfl⟩
  have hcomp' : inner ℝ v (κ • T w) < inner ℝ v m := by
    rw [hv, hv]
    exact (hL _ hwK).trans hu
  have heq (y : F) : inner ℝ e y = ‖v‖⁻¹ * inner ℝ v y := real_inner_smul_left _ _ _
  have hlt : inner ℝ e (κ • T w) < inner ℝ e m := by
    rw [heq, heq]
    exact mul_lt_mul_of_pos_left hcomp' (inv_pos.mpr hvnorm)
  have hlow : κ * c ≤ inner ℝ e (κ • T w) := by
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left hwc hκ.le
  have hupp : inner ℝ e m ≤ ‖m‖ := by simpa [he] using real_inner_le_norm e m
  exact (not_lt_of_ge (hlow.trans (hlt.le.trans hupp))) hm

theorem price_mean_correction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F] [CompleteSpace F]
    (T : Lp ℝ 2 μ →L[ℝ] F) (m : F) (c κ : ℝ) (hκ : 0 < κ)
    (hm : ‖m‖ < κ * c)
    (hdir : ∀ v : F, ‖v‖ = 1 → ∃ w : Lp ℝ 2 μ,
      (∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1) ∧ c ≤ inner ℝ v (T w)) :
    ∃ w : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1) ∧ κ • T w = m :=
  price_mean_correction_finite μ T m c κ hκ hm hdir

end Diffuse
