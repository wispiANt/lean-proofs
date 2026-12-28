module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-! Interpolation in reciprocal variance from monotonicity of its
positive weighted derivative. -/

open Set

namespace Chord

theorem positive_derivative_region_monotone {F : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hF : ContinuousOn F (Icc u v))
    (hder : ∀ x ∈ Ioo u v, 0 < F x → 0 ≤ deriv F x)
    (hdiff : DifferentiableOn ℝ F (Ioo u v)) (hu : 0 < F u) :
    F u ≤ F v := by
  have hp : ∀ x ∈ Icc u v, 0 < F x := by
    intro t ht
    by_contra! hn
    let K := Icc u t ∩ F ⁻¹' Iic 0
    have hcont := hF.mono (Icc_subset_Icc_right ht.2)
    have hK : IsCompact K := hcont.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc _
    have hI : t ∈ K := ⟨⟨ht.1, le_rfl⟩, hn⟩
    obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨t,hI⟩ continuous_id.continuousOn
    have hz₀ : u < z := hz.1.1.lt_of_ne (fun he => hu.not_ge (he ▸ hz.2))
    have hz₁ : z ≤ v := hz.1.2.trans ht.2
    have hm : MonotoneOn F (Icc u z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact hF.mono (Icc_subset_Icc_right hz₁)
      · rw [interior_Icc]
        exact hdiff.mono (Ioo_subset_Ioo_right hz₁)
      · intro x hx
        rw [interior_Icc] at hx
        apply hder x ⟨hx.1,hx.2.trans_le hz₁⟩
        by_contra! h
        exact hx.2.not_ge (hmin ⟨⟨hx.1.le,hx.2.le.trans hz.1.2⟩,h⟩)
    exact hu.not_ge ((hm ⟨le_rfl,hz₀.le⟩ ⟨hz₀.le,le_rfl⟩ hz₀.le).trans hz.2)
  have hm : MonotoneOn F (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact hF
    · simpa only [interior_Icc] using hdiff
    · intro x hx
      rw [interior_Icc] at hx
      exact hder x hx (hp x ⟨hx.1.le,hx.2.le⟩)
  exact hm ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ huv

private theorem inverse_interval {u v x : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hx : x ∈ Icc v⁻¹ u⁻¹) : x⁻¹ ∈ Icc u v := by
  have hx₀ : 0 < x := (inv_pos.mpr (hu.trans_le huv)).trans_le hx.1
  have hh := (inv_le_inv₀ (inv_pos.mpr hu) hx₀).mpr hx.2
  have hh' := (inv_le_inv₀ hx₀ (inv_pos.mpr (hu.trans_le huv))).mpr hx.1
  rw [inv_inv] at hh hh'
  exact ⟨hh,hh'⟩

theorem reciprocal_variance_interpolation {G D : ℝ → ℝ} {u x v θ : ℝ}
    (hu : 0 < u) (hux : u < x) (hxv : x < v)
    (hθ : θ ∈ Icc 0 1) (hinterp : x⁻¹ = (1-θ)*u⁻¹+θ*v⁻¹)
    (hG : ∀ t ∈ Icc u v, HasDerivAt G (D t) t)
    (hposMono : ∀ a b : ℝ, a ∈ Icc u v → b ∈ Icc u v → a ≤ b →
      0 < a^2*D a → a^2*D a ≤ b^2*D b)
    (hbranch : G u < G x ∨ ∀ t ∈ Ioo u x, 0 < D t) :
    G x ≤ (1-θ)*G u+θ*G v := by
  let F (t : ℝ) := G t⁻¹
  have hX := hu.trans hux
  have hV := hX.trans hxv
  have hu' : x⁻¹ < u⁻¹ := (inv_lt_inv₀ hX hu).mpr hux
  have hv' : v⁻¹ < x⁻¹ := (inv_lt_inv₀ hV hX).mpr hxv
  have hI₁ : Icc x⁻¹ u⁻¹ ⊆ Icc v⁻¹ u⁻¹ := Icc_subset_Icc_left hv'.le
  have hI₂ : Icc v⁻¹ x⁻¹ ⊆ Icc v⁻¹ u⁻¹ := Icc_subset_Icc_right hu'.le
  have hF (t : ℝ) (ht : t ∈ Icc v⁻¹ u⁻¹) :
      HasDerivAt F (-(t⁻¹^2*D t⁻¹)) t := by
    have hT : 0 < t := (inv_pos.mpr hV).trans_le ht.1
    have h := (hG _ (inverse_interval hu (hux.trans hxv).le ht)).comp t (hasDerivAt_inv hT.ne')
    convert h using 1
    · rfl
    · rw [inv_pow]
      ring
  obtain ⟨l,hl,hls⟩ := exists_deriv_eq_slope F hu'
    (fun t ht => (hF t (hI₁ ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hF t (hI₁ ⟨ht.1.le,ht.2.le⟩)).differentiableAt.differentiableWithinAt)
  obtain ⟨r,hr,hrs⟩ := exists_deriv_eq_slope F hv'
    (fun t ht => (hF t (hI₂ ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hF t (hI₂ ⟨ht.1.le,ht.2.le⟩)).differentiableAt.differentiableWithinAt)
  have hlI := hI₁ ⟨hl.1.le,hl.2.le⟩
  have hrI := hI₂ ⟨hr.1.le,hr.2.le⟩
  rw [(hF l hlI).deriv] at hls
  rw [(hF r hrI).deriv] at hrs
  have hr₀ : 0 < r := (inv_pos.mpr hV).trans hr.1
  have hl₀ : 0 < l := (inv_pos.mpr hX).trans hl.1
  have hordered : l⁻¹ ≤ r⁻¹ := (inv_le_inv₀ hl₀ hr₀).mpr (hr.2.trans hl.1).le
  have hLp : 0 < l⁻¹^2*D l⁻¹ := by
    rcases hbranch with hlt | hD
    · have h : (F u⁻¹-F x⁻¹)/(u⁻¹-x⁻¹) < 0 := by
        unfold F
        rw [inv_inv,inv_inv]
        exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hu')
      linarith only [h,hls]
    · have hlt₁ : u < l⁻¹ := by
        have h := (inv_lt_inv₀ (inv_pos.mpr hu) hl₀).mpr hl.2
        simpa only [inv_inv] using h
      have hlt₂ : l⁻¹ < x := by
        have h := (inv_lt_inv₀ hl₀ (inv_pos.mpr hX)).mpr hl.1
        simpa only [inv_inv] using h
      exact mul_pos (sq_pos_of_pos (inv_pos.mpr hl₀)) (hD l⁻¹ ⟨hlt₁,hlt₂⟩)
  have hmono := hposMono _ _ (inverse_interval hu (hux.trans hxv).le hlI)
    (inverse_interval hu (hux.trans hxv).le hrI) hordered hLp
  have hs : (F x⁻¹-F v⁻¹)/(x⁻¹-v⁻¹) ≤ (F u⁻¹-F x⁻¹)/(u⁻¹-x⁻¹) := by
    rw [← hrs,← hls]
    exact neg_le_neg hmono
  have hclear := (div_le_div_iff₀ (sub_pos.mpr hv') (sub_pos.mpr hu')).mp hs
  have hAB : u⁻¹-x⁻¹ = θ*(u⁻¹-v⁻¹) := by rw [hinterp]; ring
  have hBC : x⁻¹-v⁻¹ = (1-θ)*(u⁻¹-v⁻¹) := by rw [hinterp]; ring
  rw [hAB,hBC] at hclear
  have hcommon : 0 < u⁻¹-v⁻¹ := sub_pos.mpr (hv'.trans hu')
  have hlin : (F x⁻¹-F v⁻¹)*θ ≤ (F u⁻¹-F x⁻¹)*(1-θ) := by
    rw [← mul_assoc,← mul_assoc] at hclear
    exact (mul_le_mul_iff_of_pos_right hcommon).mp hclear
  unfold F at hlin
  simp only [inv_inv] at hlin
  nlinarith only [hlin]

end Chord
