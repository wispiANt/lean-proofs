module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! A centered weight with signs positive, negative, positive is
nonnegatively correlated with any convex function whenever its
zeroth and first moments vanish. -/

open MeasureTheory Set

namespace Chord

private theorem chord_residual_signs {S : Set ℝ} {F : ℝ → ℝ} (hF : ConvexOn ℝ S F)
    {l r : ℝ} (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r) :
    let L (t : ℝ) := F l+(F r-F l)/(r-l)*(t-l)
    ∀ t ∈ S, (l ≤ t → t ≤ r → F t ≤ L t) ∧
      (t ≤ l → L t ≤ F t) ∧ (r ≤ t → L t ≤ F t) := by
  intro L t ht
  have hd : 0 < r-l := sub_pos.mpr hlr
  refine ⟨?_,?_,?_⟩
  · intro hlt htr
    let a := (r-t)/(r-l)
    let b := (t-l)/(r-l)
    have hab : a+b = 1 := by
      dsimp only [a,b]
      rw [← add_div,show r-t+(t-l) = r-l by ring,div_self hd.ne']
    have he : a*l+b*r=t := by dsimp [a,b]; field_simp [hd.ne']; ring
    have h := hF.2 hl hr (div_nonneg (sub_nonneg.mpr htr) hd.le)
      (div_nonneg (sub_nonneg.mpr hlt) hd.le) hab
    simp only [smul_eq_mul] at h
    rw [he] at h
    have hline : a*F l+b*F r=L t := by dsimp [a,b,L]; field_simp [hd.ne']; ring
    rwa [hline] at h
  · intro htl
    have htr : 0 < r-t := sub_pos.mpr (htl.trans_lt hlr)
    let a := (r-l)/(r-t)
    let b := (l-t)/(r-t)
    have hab : a+b = 1 := by dsimp only [a,b]; rw [← add_div,show r-l+(l-t)=r-t by ring,div_self htr.ne']
    have he : a*t+b*r=l := by dsimp [a,b]; field_simp [htr.ne']; ring
    have h := hF.2 ht hr (div_nonneg hd.le htr.le) (div_nonneg (sub_nonneg.mpr htl) htr.le) hab
    simp only [smul_eq_mul] at h
    rw [he] at h
    have hL : a*L t+b*F r=F l := by dsimp [L,a,b]; field_simp [hd.ne',htr.ne']; ring
    have := sub_le_sub_right h (b*F r)
    rw [← hL] at this
    rw [add_sub_cancel_right,add_sub_cancel_right] at this
    exact (mul_le_mul_iff_of_pos_left (div_pos hd htr)).mp this
  · intro hrt
    have hlt : 0 < t-l := sub_pos.mpr (hlr.trans_le hrt)
    let a := (t-r)/(t-l)
    let b := (r-l)/(t-l)
    have hab : a+b = 1 := by dsimp only [a,b]; rw [← add_div,show t-r+(r-l)=t-l by ring,div_self hlt.ne']
    have he : a*l+b*t=r := by dsimp [a,b]; field_simp [hlt.ne']; ring
    have h := hF.2 hl ht (div_nonneg (sub_nonneg.mpr hrt) hlt.le) (div_nonneg hd.le hlt.le) hab
    simp only [smul_eq_mul] at h
    rw [he] at h
    have hL : a*F l+b*L t=F r := by dsimp [L,a,b]; field_simp [hd.ne',hlt.ne']; ring
    have hh : a*F l+b*L t ≤ a*F l+b*F t := hL ▸ h
    exact (mul_le_mul_iff_of_pos_left (div_pos hd hlt)).mp ((add_le_add_iff_left _).mp hh)

theorem weighted_convex_comparison_two_crossings {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u W : Ω → ℝ} {F : ℝ → ℝ} {S : Set ℝ} {l r : ℝ}
    (hF : ConvexOn ℝ S F) (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r)
    (hu : ∀ᵐ z ∂μ, u z ∈ S)
    (hW : Integrable W μ) (hWu : Integrable (fun z => W z*u z) μ)
    (hWF : Integrable (fun z => W z*F (u z)) μ)
    (h₀ : ∫ z, W z ∂μ = 0) (h₁ : ∫ z, W z*u z ∂μ = 0)
    (hSigns : ∀ᵐ z ∂μ, (u z < l → 0 ≤ W z) ∧
      (l ≤ u z → u z ≤ r → W z ≤ 0) ∧ (r < u z → 0 ≤ W z)) :
    0 ≤ ∫ z, W z*F (u z) ∂μ := by
  let B := (F r-F l)/(r-l)
  let A := F l-B*l
  let g (z : Ω) := A*W z+B*(W z*u z)
  have hg : Integrable g μ := (hW.const_mul A).add (hWu.const_mul B)
  have he : (∫ z, g z ∂μ) = 0 := by
    unfold g
    rw [integral_add (hW.const_mul A) (hWu.const_mul B),integral_const_mul,integral_const_mul,
      h₀,h₁,mul_zero,mul_zero,add_zero]
  rw [← he]
  apply integral_mono_ae hg hWF
  filter_upwards [hu,hSigns] with z huz hz
  have hline : g z = W z * (F l+B*(u z-l)) := by unfold g A; ring
  rw [hline]
  obtain ⟨hm,hleft,hright⟩ := chord_residual_signs hF hl hr hlr (u z) huz
  by_cases hzl : u z < l
  · exact mul_le_mul_of_nonneg_left (hleft hzl.le) (hz.1 hzl)
  · by_cases hzr : r < u z
    · exact mul_le_mul_of_nonneg_left (hright hzr.le) (hz.2.2 hzr)
    · exact mul_le_mul_of_nonpos_left (hm (le_of_not_gt hzl) (le_of_not_gt hzr))
        (hz.2.1 (le_of_not_gt hzl) (le_of_not_gt hzr))

end Chord
