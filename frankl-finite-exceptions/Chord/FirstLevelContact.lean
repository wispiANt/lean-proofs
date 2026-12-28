module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-! A first-contact argument for strict bounds along a level curve. -/

open Filter Set
open scoped Topology

namespace Chord

theorem deriv_nonneg_at_first_level_contact {F : ℝ → ℝ} {l a t : ℝ}
    (hat : a < t) (ht : F t = l) (hF : ∀ x ∈ Ioo a t, F x < l)
    {D : ℝ} (hD : HasDerivAt F D t) : 0 ≤ D := by
  have hS := hD.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)
  have hp : ∀ᶠ u in 𝓝[<] t, 0 ≤ slope F t u := by
    filter_upwards [Ioo_mem_nhdsLT hat] with u hu
    rw [slope_def_field,ht]
    exact div_nonneg_iff.mpr (Or.inr ⟨sub_nonpos.mpr (hF u hu).le,
      (sub_nonpos.mpr hu.2.le)⟩)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hS hp

theorem lt_level_on_Icc_of_deriv_neg_at_level {F : ℝ → ℝ} {l a b : ℝ}
    (hF : ContinuousOn F (Icc a b)) (ha : F a < l)
    (hD : ∀ t ∈ Ioc a b, F t = l → ∃ D < 0, HasDerivAt F D t) :
    ∀ t ∈ Icc a b, F t < l := by
  intro t ht
  by_contra! hn
  let K := Icc a t ∩ F ⁻¹' Ici l
  have hcont : ContinuousOn F (Icc a t) := hF.mono (Icc_subset_Icc_right ht.2)
  have hK : IsCompact K := hcont.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc _
  have hnK : t ∈ K := ⟨⟨ht.1,le_rfl⟩,hn⟩
  obtain ⟨v,hv,hmin⟩ := hK.exists_isMinOn ⟨t,hnK⟩ continuous_id.continuousOn
  have hav : a < v := hv.1.1.lt_of_ne (fun he => ha.not_ge (he ▸ hv.2))
  have hvb : v ≤ b := hv.1.2.trans ht.2
  have hbefore (x : ℝ) (hx : x ∈ Ioo a v) : F x < l := by
    by_contra! hh
    exact hx.2.not_ge (hmin ⟨⟨hx.1.le,hx.2.le.trans hv.1.2⟩,hh⟩)
  have he : F v = l := by
    refine hv.2.antisymm' ?_
    by_contra! hz
    have hct : ContinuousOn F (Icc a v) := hcont.mono (Icc_subset_Icc_right hv.1.2)
    obtain ⟨u,hu,he'⟩ := intermediate_value_Icc hav.le hct
      (show l ∈ Icc (F a) (F v) from ⟨ha.le,hz.le⟩)
    have huv : u < v := hu.2.lt_of_ne (fun hh => hz.ne' (hh ▸ he'))
    have hau : a < u := hu.1.lt_of_ne (fun hh => ha.ne (hh ▸ he'))
    exact (hbefore u ⟨hau,huv⟩).ne he'
  obtain ⟨D,hD₀,hDv⟩ := hD v ⟨hav,hvb⟩ he
  exact hD₀.not_ge (deriv_nonneg_at_first_level_contact hav he hbefore hDv)

theorem le_level_on_Icc_of_deriv_neg_at_level {F : ℝ → ℝ} {l a b : ℝ}
    (hF : ContinuousOn F (Icc a b)) (ha : F a ≤ l)
    (hD : ∀ t ∈ Icc a b, F t = l → ∃ D < 0, HasDerivAt F D t) :
    ∀ t ∈ Icc a b, F t ≤ l := by
  intro t ht
  by_cases hae : F a < l
  · exact (lt_level_on_Icc_of_deriv_neg_at_level hF hae
      (fun x hx => hD x ⟨hx.1.le,hx.2⟩) t ht).le
  · have he : F a = l := ha.antisymm (le_of_not_gt hae)
    by_cases hat : a = t
    · exact hat ▸ ha
    have hlt : a < t := ht.1.lt_of_ne hat
    obtain ⟨D,hD₀,hDa⟩ := hD a ⟨le_rfl,ht.1.trans ht.2⟩ he
    have htend := hDa.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
    have hf := htend.eventually (Iio_mem_nhds hD₀)
    have hsetA : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a t := Ioo_mem_nhdsGT hlt
    have hset : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a t ∧ slope F a x < 0 :=
      Filter.Eventually.and hsetA hf
    obtain ⟨x,hx,hS⟩ := hset.exists
    have hFx : F x < l := by
      rw [slope_def_field,he] at hS
      have h := (div_lt_iff₀ (sub_pos.mpr hx.1)).mp hS
      rw [zero_mul] at h
      exact sub_neg.mp h
    have hsub : Icc x t ⊆ Icc a b := fun _ hz =>
      ⟨hx.1.le.trans hz.1,hz.2.trans ht.2⟩
    exact (lt_level_on_Icc_of_deriv_neg_at_level (hF.mono hsub) hFx
      (fun y hy => hD y (hsub ⟨hy.1.le,hy.2⟩)) t ⟨hx.2.le,le_rfl⟩).le

end Chord
