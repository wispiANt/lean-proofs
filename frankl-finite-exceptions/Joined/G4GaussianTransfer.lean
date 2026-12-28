module

public import Joined.G4CarrierMass
public import Joined.G4Enlargement

@[expose] public section

/-! Passing from the enlarged carrier to the unexpanded section and
showing that the selected direction has vanishing end projection. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace symmDiff

noncomputable section

namespace Diffuse

theorem g4Halfspace_symmDiff_mass {M : ℕ} (v : Vec M) (hv : ‖v‖ = 1) (s t : ℝ) :
    (stdGaussian (Vec M)).real (g4Halfspace v s ∆ g4Halfspace v t) =
      |cdf (gaussianReal 0 1) s-cdf (gaussianReal 0 1) t| := by
  wlog h : s ≤ t generalizing s t
  · rw [symmDiff_comm,abs_sub_comm]
    exact this t s (le_of_not_ge h)
  have hsub : g4Halfspace v t ⊆ g4Halfspace v s := fun _ hx => h.trans_lt hx
  have he : g4Halfspace v s ∆ g4Halfspace v t = g4Halfspace v s \ g4Halfspace v t := by
    ext x
    simp only [Set.mem_symmDiff,Set.mem_sdiff]
    exact ⟨fun hx => hx.elim id (fun ht => (ht.2 (hsub ht.1)).elim),Or.inl⟩
  rw [he,measureReal_sdiff hsub (g4Halfspace_measurable _ _),
    g4Halfspace_mass v hv,g4Halfspace_mass v hv,abs_of_nonpos]
  · ring
  exact sub_nonpos.mpr ((cdf (gaussianReal 0 1)).mono h)

theorem G4_gaussian_transfer (s : Window.Sequence) (hs : s.Base) (C : ℝ)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop)
    (v : (i : ℕ) → Vec (s.params i).n)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hv : ∀ᶠ i in atTop, ‖v i‖ = 1)
    (hLower : ∀ᶠ i in atTop, let a := s.params i
      1/2-δ i ≤ (stdGaussian (Vec a.n)).real (g4Section C a (s.family i)))
    (hClose : Tendsto (fun i => let a := s.params i
      (stdGaussian (Vec a.n)).real (g4Carrier C a (s.family i) ∆ g4Halfspace (v i) 0)) atTop (𝓝 0)) :
    Tendsto (fun i => let a := s.params i
      (stdGaussian (Vec a.n)).real (g4Section C a (s.family i) ∆ g4Halfspace (v i) 0)) atTop (𝓝 0) ∧
    Tendsto (fun i => let a := s.params i
      ‖(endPrefixSpan a.n (a.r*g4Resolution a)).starProjection (v i)‖) atTop (𝓝 0) := by
  let G (i : ℕ) := stdGaussian (Vec (s.params i).n)
  let h (i : ℕ) := g4Shift C (s.params i)
  let E₀ (i : ℕ) := g4Section C (s.params i) (s.family i)
  let E (i : ℕ) := g4Carrier C (s.params i) (s.family i)
  let H (i : ℕ) := g4Halfspace (v i) 0
  let A (i : ℕ) := (fun x => x+h i) ⁻¹' E₀ i
  let V (i : ℕ) := endPrefixSpan (s.params i).n ((s.params i).r*g4Resolution (s.params i))
  let ρ (i : ℕ) := ‖(V i).starProjection (v i)‖
  have hAm (i : ℕ) : MeasurableSet (A i) :=
    (gaussianSection_isClosed _ _ _ _).measurableSet.preimage (by fun_prop)
  have hEm (i : ℕ) : MeasurableSet (E i) := (G4_carrier_isClosed C _ _).measurableSet
  have hHm (i : ℕ) : MeasurableSet (H i) := g4Halfspace_measurable _ _
  have hAE (i : ℕ) (w : Vec (s.params i).n) (hwV : w ∈ V i) (hw : ‖w‖ ≤ 1)
      (x : Vec (s.params i).n) (hx : x ∈ A i) : x+w ∈ E i := by
    exact ⟨x+h i,hx,w,⟨hwV,hw⟩,by rw [add_sub_cancel_right]⟩
  have hAlow : ∀ᶠ i in atTop, 1/2-δ i-g4ShiftBound C (s.params i) ≤ (G i).real (A i) := by
    filter_upwards [hLower] with i hi
    have hb := stdGaussian_translate_mass_diff_le (h i) (E₀ i)
      (gaussianSection_isClosed _ _ _ _).measurableSet
    have hmap : ((G i).map (fun x => x+h i)).real (E₀ i) = (G i).real (A i) := by
      have hm : MeasurableSet (E₀ i) := (gaussianSection_isClosed _ _ _ _).measurableSet
      rw [measureReal_def,measureReal_def,Measure.map_apply (by fun_prop) hm]
    rw [hmap] at hb
    have hl := (abs_le.mp hb).1
    change _ ≤ (G i).real (E₀ i) at hi
    change -(g4ShiftBound C (s.params i)) ≤ (G i).real (A i)-(G i).real (E₀ i) at hl
    linarith only [hi,hl]
  have hAs : Tendsto (fun i => (G i).real (A i ∆ H i)) atTop (𝓝 0) := by
    have hh := (hδ.add (G4_shift_bound_tendsto s hs C hLam)).add (hClose.const_mul 2)
    rw [mul_zero,add_zero,add_zero] at hh
    refine tendsto_const_nhds.squeeze' hh (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
    filter_upwards [hv,hAlow] with i hi hli
    have hsub : A i ⊆ E i := fun x hx => by
      simpa only [add_zero] using hAE i 0 (Submodule.zero_mem _) (by simp) x hx
    have hd := g4_symmDiff_of_subset (A i) (E i) (H i) (hAm i) hsub
    have hm : (G i).real (H i) = 1/2 := by
      change (stdGaussian _).real (g4Halfspace _ _) = _
      rw [g4Halfspace_mass _ hi,g4_gaussian_cdf_zero]
      norm_num
    change (G i).real (A i ∆ H i) ≤ (G i).real (H i) - (G i).real (A i) +
      2*(G i).real (E i ∆ H i) at hd
    linarith only [hd,hm,hli]
  constructor
  · let B (i : ℕ) := (fun x => x-h i) ⁻¹' H i
    have hshift := G4_shift_tendsto s hs C hLam
    have hb (i : ℕ) : B i = g4Halfspace (v i) ⟪v i,h i⟫ := by
      change (fun x => x-h i) ⁻¹' g4Halfspace (v i) 0 = _
      simp only [sub_eq_add_neg,g4Halfspace_translate,inner_neg_right,zero_add,neg_neg]
    have hb₀ : Tendsto (fun i => ⟪v i,h i⟫) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_const_nhds.squeeze' hshift (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      filter_upwards [hv] with i hi
      simpa [Real.norm_eq_abs,hi] using abs_real_inner_le_norm (v i) (h i)
    have hc : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hcdf : Tendsto (fun i => |cdf (gaussianReal 0 1) ⟪v i,h i⟫ -
        cdf (gaussianReal 0 1) 0|) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,sub_self,abs_zero] using
        (((cdf_continuousAt_of_null_singletons (gaussianReal 0 1) 0).tendsto.comp hb₀).sub_const (cdf (gaussianReal 0 1) 0)).abs
    have hu : Tendsto (fun i => (G i).real (E₀ i ∆ B i)) atTop (𝓝 0) := by
      have hlim := (hAs.sqrt).const_mul (Real.exp (1/2))
      rw [Real.sqrt_zero,mul_zero] at hlim
      refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
      filter_upwards [hshift.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with i hi
      have he : (fun x => x + -h i) ⁻¹' (A i ∆ H i) = E₀ i ∆ B i := by
        ext x
        simp [A,B,Set.mem_symmDiff,sub_eq_add_neg,add_assoc]
      have hmap : ((G i).map (fun x => x+ -h i)).real (A i ∆ H i) = (G i).real (E₀ i ∆ B i) := by
        rw [measureReal_def,measureReal_def,Measure.map_apply (by fun_prop) ((hAm i).symmDiff (hHm i)),he]
      have hbound := stdGaussian_translate_small_mass (-h i) (A i ∆ H i) ((hAm i).symmDiff (hHm i))
      rw [hmap,norm_neg] at hbound
      refine hbound.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _))
      nlinarith only [norm_nonneg (h i),hi,mul_nonneg (norm_nonneg (h i)) (sub_nonneg.mpr hi.le)]
    have ht := hu.add hcdf
    rw [add_zero] at ht
    refine tendsto_const_nhds.squeeze' ht (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
    filter_upwards [hv] with i hi
    have hbound := measureReal_symmDiff_le (μ := G i) (s := E₀ i) (t := B i) (H i)
    have hmass : (G i).real (B i ∆ H i) =
        |cdf (gaussianReal 0 1) ⟪v i,h i⟫ - cdf (gaussianReal 0 1) 0| := by
      rw [hb i]
      exact g4Halfspace_symmDiff_mass _ hi _ _
    rwa [hmass] at hbound
  · have ht := hAs.add ((hClose.sqrt).const_mul (Real.exp (1/2)))
    rw [Real.sqrt_zero,mul_zero,add_zero] at ht
    apply tendsto_order.mpr
    constructor
    · exact fun b hb => Eventually.of_forall fun i => hb.trans_le (norm_nonneg _)
    · intro b hb
      have hp : 0 < cdf (gaussianReal 0 1) b - 1/2 := sub_pos.mpr
        (by simpa only [g4_gaussian_cdf_zero] using g4_gaussian_cdf_strictMono hb)
      filter_upwards [hv,ht.eventually (gt_mem_nhds hp)] with i hi hti
      have he := g4_end_projection_inequality (A i) (E i) (hEm i) (v i) hi (V i) (hAE i)
      change cdf (gaussianReal 0 1) (ρ i)-1/2 ≤ _ at he
      exact g4_gaussian_cdf_strictMono.lt_iff_lt.mp (by linarith only [he,hti])

end Diffuse
