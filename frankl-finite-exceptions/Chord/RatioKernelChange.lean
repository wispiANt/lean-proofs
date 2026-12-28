module

public import Chord.TiltJIntegrable
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.Order.MonotoneContinuity

@[expose] public section

/-! Invert the common kernel on each half-line and transfer the J
integrals to a single positive coordinate. -/

open Filter Set MeasureTheory
open scoped Topology

namespace Chord

noncomputable def halfKernelSlope (a t : ℝ) : ℝ :=
  Real.exp (a*t)*(1-Real.exp (-t))

theorem hasDerivAt_halfKernelSlope_input (a t : ℝ) :
    HasDerivAt (halfKernel a) (halfKernelSlope a t) t := by
  have h : Continuous (halfKernelSlope a) := by unfold halfKernelSlope; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem halfKernelSlope_pos (a : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < halfKernelSlope a t :=
  mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)))

theorem halfKernel_strictMonoOn (a : ℝ) : StrictMonoOn (halfKernel a) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact fun t _ => (hasDerivAt_halfKernelSlope_input a t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_halfKernelSlope_input a t).deriv]
    exact halfKernelSlope_pos a ht

theorem halfKernel_pos (a : ℝ) {t : ℝ} (ht : 0 < t) : 0 < halfKernel a t := by
  have h := halfKernel_strictMonoOn a (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (mem_Ici.mpr ht.le) ht
  simpa only [halfKernel,intervalIntegral.integral_same] using h

theorem halfKernel_tendsto_atTop {a : ℝ} (ha : 0 < a) : Tendsto (halfKernel a) atTop atTop := by
  let C := (1-Real.exp (-1))*Real.exp (-a)
  have hC : 0 < C :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (Real.exp_pos _)
  have hexp : Tendsto (fun s : ℝ => Real.exp (a*s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  have ht : Tendsto (fun s : ℝ => C*Real.exp (a*s)) atTop atTop := hexp.const_mul_atTop hC
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨2, fun _ h => halfKernel_exp_lower ha.le h⟩) ht

theorem exists_halfKernel_inverse {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ∃ t > 0, halfKernel a t = y := by
  have hh := (halfKernel_tendsto_atTop ha).eventually (eventually_ge_atTop y)
  have hh' : ∀ᶠ t in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
  obtain ⟨t,ht,ht₀⟩ := (hh.and hh').exists
  have hC : Continuous (halfKernel a) := continuous_iff_continuousAt.mpr
    fun s => (hasDerivAt_halfKernelSlope_input a s).continuousAt
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc ht₀ hC.continuousOn
    (show y ∈ Icc (halfKernel a 0) (halfKernel a t) from
      ⟨by simpa only [halfKernel,intervalIntegral.integral_same] using hy.le,ht⟩)
  refine ⟨v,hv.1.lt_of_ne ?_,he⟩
  intro h
  have hh := he
  rw [← h,halfKernel,intervalIntegral.integral_same] at hh
  exact hy.ne' hh.symm

noncomputable def halfKernelInverse {a : ℝ} (ha : 0 < a) (t : ℝ) : ℝ :=
  if ht : 0 < t then (exists_halfKernel_inverse ha ht).choose else 0

theorem halfKernelInverse_spec {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 < halfKernelInverse ha t ∧ halfKernel a (halfKernelInverse ha t) = t := by
  rw [halfKernelInverse,dite_eq_left ht]
  exact (exists_halfKernel_inverse ha ht).choose_spec

theorem halfKernelInverse_of_halfKernel {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    halfKernelInverse ha (halfKernel a t) = t := by
  have h := halfKernelInverse_spec ha (halfKernel_pos a ht)
  exact (halfKernel_strictMonoOn a).injOn h.1.le ht.le h.2

theorem continuousOn_halfKernelInverse {a : ℝ} (ha : 0 < a) :
    ContinuousOn (halfKernelInverse ha) (Ioi 0) := by
  let f (t : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨halfKernel a t,halfKernel_pos a t.property⟩
  have hm : StrictMono f := fun t u h =>
    halfKernel_strictMonoOn a (mem_Ici.mpr t.property.le) (mem_Ici.mpr u.property.le) h
  have hsurj : Function.Surjective f := by
    intro u
    obtain ⟨t,ht,he⟩ := exists_halfKernel_inverse ha u.property
    exact ⟨⟨t,ht⟩,Subtype.ext he⟩
  let e := hm.orderIsoOfSurjective f hsurj
  have hc : Continuous (fun t : Ioi (0 : ℝ) => ((e.symm t : Ioi (0 : ℝ)) : ℝ)) :=
    continuous_subtype_val.comp e.symm.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  convert hc using 1
  funext t
  have h : halfKernel a (e.symm t : ℝ) = t := congrArg Subtype.val (e.apply_symm_apply t)
  change halfKernelInverse ha t = _
  rw [← h,halfKernelInverse_of_halfKernel ha (e.symm t).property]

theorem halfKernel_image_Ioi {a : ℝ} (ha : 0 < a) :
    halfKernel a '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact halfKernel_pos a hs
  · intro ht
    obtain ⟨s,hs,he⟩ := exists_halfKernel_inverse ha ht
    exact ⟨s,hs,he⟩

theorem integrableOn_halfKernel_change {a : ℝ} (ha : 0 < a) (F W : ℝ → ℝ)
    (hI : IntegrableOn (fun s => W (halfKernel a s)*F s) (Ioi 0)) :
    IntegrableOn (fun t => W t*F (halfKernelInverse ha t)/halfKernelSlope a (halfKernelInverse ha t))
      (Ioi 0) := by
  rw [← halfKernel_image_Ioi ha,
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi
      (fun s _ => (hasDerivAt_halfKernelSlope_input a s).hasDerivWithinAt)
      ((halfKernel_strictMonoOn a).monotoneOn.mono (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0))]
  apply hI.congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only [smul_eq_mul]
  rw [halfKernelInverse_of_halfKernel ha ht,mul_comm (halfKernelSlope a t),
    div_mul_cancel₀ _ (halfKernelSlope_pos a ht).ne']

theorem integral_halfKernel_change {a : ℝ} (ha : 0 < a) (F W : ℝ → ℝ) :
    (∫ s in Ioi (0 : ℝ), W (halfKernel a s)*F s) =
      ∫ t in Ioi (0 : ℝ), W t*F (halfKernelInverse ha t)/halfKernelSlope a (halfKernelInverse ha t) := by
  have hI := halfKernel_image_Ioi ha
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun s _ => (hasDerivAt_halfKernelSlope_input a s).hasDerivWithinAt)
    ((halfKernel_strictMonoOn a).monotoneOn.mono (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0))
    (fun t => W t*F (halfKernelInverse ha t)/halfKernelSlope a (halfKernelInverse ha t))
  rw [hI] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only [smul_eq_mul]
  rw [halfKernelInverse_of_halfKernel ha ht]
  rw [mul_comm (halfKernelSlope a t),div_mul_cancel₀ _ (halfKernelSlope_pos a ht).ne']

end Chord
