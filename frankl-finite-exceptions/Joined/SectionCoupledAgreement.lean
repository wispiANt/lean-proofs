module

public import Joined.SectionCarrierLimit
public import Joined.SectionMonotoneScore

@[expose] public section

/-! Transfer of the one-sided section coverage to agreement on the
joint coupling, including the small logarithmic translation. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal RealInnerProductSpace symmDiff
noncomputable section

namespace Diffuse

theorem section_translate_mass_diff {T : Type*} [Fintype T] [MeasurableSpace T]
    [DiscreteMeasurableSpace T] {M : ℕ} (π : PMF T) (h : Vec M)
    (E : Set (T × Vec M)) (hE : MeasurableSet E) :
    let Q := π.toMeasure.prod (stdGaussian (Vec M))
    |Q.real ((fun x : T × Vec M => (x.1,x.2+h)) ⁻¹' E) - Q.real E| ≤
      Real.sqrt (Real.exp (‖h‖^2)-1) := by
  intro Q
  let γ := stdGaussian (Vec M)
  let A (τ : T) := Prod.mk τ ⁻¹' E
  let B (τ : T) := (fun x => x+h) ⁻¹' A τ
  let F := (fun x : T × Vec M => (x.1,x.2+h)) ⁻¹' E
  have hF : MeasurableSet F := hE.preimage (by fun_prop)
  have hMass (S : Set (T × Vec M)) (hS : MeasurableSet S) :
      Q.real S = ∑ τ, (π τ).toReal*γ.real (Prod.mk τ ⁻¹' S) := by
    rw [measureReal_def,Measure.prod_apply hS,lintegral_fintype,ENNReal.toReal_sum]
    · simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),measureReal_def,
        ENNReal.toReal_mul,mul_comm]
      rfl
    · intro τ _
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [show (fun x : T × Vec M => (x.1,x.2+h)) ⁻¹' E = F from rfl,hMass F hF,hMass E hE,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h₀ (τ : T) : |γ.real (B τ)-γ.real (A τ)| ≤ Real.sqrt (Real.exp (‖h‖^2)-1) := by
    have hAm := hE.preimage (measurable_const.prodMk measurable_id : Measurable (Prod.mk τ))
    have hh := stdGaussian_translate_mass_diff_le h (A τ) hAm
    change |(γ.map (fun x => x+h)).real (A τ)-γ.real (A τ)| ≤ _ at hh
    rwa [map_measureReal_apply (by fun_prop) hAm] at hh
  have hSum : ∑ τ, (π τ).toReal = 1 := by
    have h := π.tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun τ _ => π.apply_ne_top τ),h,ENNReal.toReal_one]
  change (∑ τ, |(π τ).toReal * γ.real (B τ)-(π τ).toReal*γ.real (A τ)|) ≤ _
  simp_rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact (sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (h₀ τ) ENNReal.toReal_nonneg).trans_eq
    (by rw [← sum_mul,hSum,one_mul])

set_option maxHeartbeats 1100000 in
theorem section_coupled_agreement {T Ω : ℕ → Type*} [∀ i, Fintype (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, DiscreteMeasurableSpace (T i)] [∀ i, MeasurableSpace (Ω i)]
    {M : ℕ → ℕ} (π : ∀ i, PMF (T i)) (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (G : ∀ i, Ω i → T i × Vec (M i)) (hG : ∀ i, Measurable (G i))
    (hLaw : ∀ i, (μ i).map (G i) = (π i).toMeasure.prod (stdGaussian (Vec (M i))))
    (D : ∀ i, Set (Ω i)) (hDm : ∀ i, MeasurableSet (D i)) (E₀ E : ∀ i, Set (T i × Vec (M i)))
    (hE₀ : ∀ i, MeasurableSet (E₀ i)) (hE : ∀ i, MeasurableSet (E i))
    (z : ∀ i, T i → ℝ) (v h : ∀ i, Vec (M i))
    (hv : ∀ i, ‖v i‖ ≤ 1) (hh : Tendsto (fun i => ‖h i‖) atTop (𝓝 0))
    (ε lower : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hLower : Tendsto lower atTop (𝓝 (1/2)))
    (hD : ∀ᶠ i in atTop, lower i ≤ (μ i).real (D i))
    (hAE : ∀ᶠ i in atTop, (fun x : T i × Vec (M i) => (x.1,x.2+h i)) ⁻¹' E₀ i ⊆ E i)
    (hCDF : ∀ a, Tendsto (fun i => ((π i).toMeasure.prod (stdGaussian (Vec (M i)))).real
      (sectionTestSet (z i) (v i) a)) atTop (𝓝 (cdf (gaussianReal 0 1) a)))
    (hExcess : Tendsto (fun i => ((π i).toMeasure.prod (stdGaussian (Vec (M i)))).real
      (E i \ sectionTestSet (z i) (v i) (ε i))) atTop (𝓝 0))
    (hCover : Tendsto (fun i => (μ i).real (D i \ (G i ⁻¹' E₀ i))) atTop (𝓝 0)) :
    let Q (i : ℕ) := (π i).toMeasure.prod (stdGaussian (Vec (M i)))
    let A (i : ℕ) := (fun x : T i × Vec (M i) => (x.1,x.2+h i)) ⁻¹' E₀ i
    let H (i : ℕ) := sectionTestSet (z i) (v i) 0
    Tendsto (fun i => (Q i).real (E i ∆ H i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (Q i).real (A i ∆ H i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (μ i).real (D i)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun i => (μ i).real (D i ∆ (G i ⁻¹' H i))) atTop (𝓝 0) := by
  intro Q A H
  let C (i : ℕ) (t : ℝ) := (Q i).real (sectionTestSet (z i) (v i) t)
  let Φ (t : ℝ) := cdf (gaussianReal 0 1) t
  let F (i : ℕ) (x : T i × Vec (M i)) := z i x.1+⟪v i,x.2⟫
  have hΦ : Continuous Φ := by
    letI := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    exact continuous_iff_continuousAt.mpr (cdf_continuousAt_of_null_singletons _)
  have hΦ₀ : Φ 0 = 1/2 := g4_gaussian_cdf_zero
  have hCMono (i : ℕ) : Monotone (C i) := fun _ _ ht => measureReal_mono (fun _ hx =>
    (show _ ≤ _ from hx).trans ht)
  have hF (i : ℕ) : Measurable (F i) :=
    (Measurable.of_discrete.comp measurable_fst).add
      ((innerSL ℝ (v i)).continuous.measurable.comp measurable_snd)
  have hCut (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) :
      Tendsto (fun i => C i (t i)) atTop (𝓝 (1/2)) := by
    rw [← hΦ₀]
    exact section_move_cdf C Φ hΦ hCMono hCDF t 0 ht
  have hCut₀ : Tendsto (fun i => C i 0) atTop (𝓝 (1/2)) := hCut (fun _ => 0) tendsto_const_nhds
  have hMap (i : ℕ) (S : Set (T i × Vec (M i))) (hS : MeasurableSet S) :
      (μ i).real (G i ⁻¹' S) = (Q i).real S := by
    rw [← map_measureReal_apply (hG i) hS,hLaw i]
  let err (i : ℕ) := (μ i).real (D i \ (G i ⁻¹' E₀ i))+Real.sqrt (Real.exp (‖h i‖^2)-1)
  have hErr : Tendsto err atTop (𝓝 0) := by
    have h := (((Real.continuous_exp.continuousAt (x := 0)).tendsto.comp
      (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hh.pow 2)).sub_const 1).sqrt
    simp only [zero_pow (by decide : 2 ≠ 0),Real.exp_zero,sub_self,Real.sqrt_zero] at h
    simpa only [Function.comp_apply,add_zero,err] using hCover.add h
  have hDensity : ∀ᶠ i in atTop, lower i ≤ (μ i).real (D i) ∧
      (μ i).real (D i) ≤ (Q i).real (A i)+err i := by
    filter_upwards [hD] with i hi
    refine ⟨hi,?_⟩
    have hSub : D i ⊆ (G i ⁻¹' E₀ i) ∪ (D i \ (G i ⁻¹' E₀ i)) := by
      intro x hx
      by_cases h : G i x ∈ E₀ i
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩
    have hhD := (measureReal_mono (μ := μ i) hSub).trans (measureReal_union_le _ _)

    rw [hMap i _ (hE₀ i)] at hhD
    have hShift := (abs_le.mp (section_translate_mass_diff (π i) (h i) (E₀ i) (hE₀ i))).1
    change -Real.sqrt (Real.exp (‖h i‖^2)-1) ≤ (Q i).real (A i)-(Q i).real (E₀ i) at hShift
    change _ ≤ (Q i).real (A i)+((μ i).real (D i \ G i ⁻¹' E₀ i)+Real.sqrt (Real.exp (‖h i‖^2)-1))
    linarith only [hhD,hShift]
  have hAm (i : ℕ) : MeasurableSet (A i) := (hE₀ i).preimage (by fun_prop)
  have hHm (i : ℕ) : MeasurableSet (H i) := hF i measurableSet_Iic
  have hX : Tendsto (fun i => (Q i).real {x | x ∈ E i ∧ ε i < F i x}) atTop (𝓝 0) := by
    refine hExcess.congr' (Eventually.of_forall fun i => ?_)
    congr 1
    ext x
    simp only [sectionTestSet,Set.mem_sdiff,Set.mem_ofPred_eq,F,not_le]
  obtain ⟨hET,hAT,hDens⟩ := section_carrier_mass_limit Q E A F ε lower
    (fun i => (μ i).real (D i)) err hE hAm hF hAE hDensity hLower hErr hCut₀ (hCut ε hε) hX
  refine ⟨hET,hAT,hDens,?_⟩
  let S (i : ℕ) := sectionTestSet (z i) (v i) (⟪v i,h i⟫)
  have hShift : Tendsto (fun i => ⟪v i,h i⟫) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv i))) hh
  have hST : Tendsto (fun i => (Q i).real (S i ∆ H i)) atTop (𝓝 0) := by
    have hSlim := ((hCut _ hShift).sub hCut₀).abs
    rw [sub_self,abs_zero] at hSlim
    refine hSlim.congr' (Eventually.of_forall fun i => ?_)
    dsimp only [C,S,H]
    by_cases ht : ⟪v i,h i⟫ ≤ 0
    · have hsub : S i ⊆ H i := fun _ hx => (show _ ≤ _ from hx).trans ht
      rw [symmDiff_comm,show H i ∆ S i = H i \ S i from symmDiff_of_ge hsub,
        measureReal_sdiff hsub (hF i measurableSet_Iic),abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub))]
    · have hsub : H i ⊆ S i := fun _ hx => (show _ ≤ _ from hx).trans (le_of_not_ge ht)
      rw [show S i ∆ H i = S i \ H i from symmDiff_of_ge hsub,
        measureReal_sdiff hsub (hHm i),abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub))]
  have hBase : Tendsto (fun i => (Q i).real (E₀ i ∆ H i)) atTop (𝓝 0) := by
    have hLim := ((hAT.sqrt.const_mul (Real.exp (1/2))).add hST)
    rw [Real.sqrt_zero,mul_zero,zero_add] at hLim
    refine tendsto_const_nhds.squeeze' hLim (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
    filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with i hi
    have hBack : (fun x : T i × Vec (M i) => (x.1,x.2-h i)) ⁻¹' (A i ∆ H i) = E₀ i ∆ S i := by
      ext x
      have he : z i x.1+(⟪v i,x.2⟫-⟪v i,h i⟫) = z i x.1+⟪v i,x.2⟫-⟪v i,h i⟫ := by ring
      simp [A,H,S,sectionTestSet,Set.mem_symmDiff,inner_sub_right,he,sub_le_iff_le_add]
    have hB := section_translate_small_mass (π i).toMeasure (-h i) (A i ∆ H i)
      ((hAm i).symmDiff (hHm i))
    rw [norm_neg] at hB
    simp only [← sub_eq_add_neg,hBack] at hB
    have hSq : ‖h i‖^2 ≤ 1 := by nlinarith only [mul_nonneg (norm_nonneg (h i)) (sub_nonneg.mpr hi.le),hi]
    exact (measureReal_symmDiff_le (μ := Q i) (s := E₀ i) (t := S i) (H i)).trans (add_le_add
      (hB.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hSq])) (Real.sqrt_nonneg _)))
      le_rfl)
  have hOneside : Tendsto (fun i => (μ i).real (D i \ (G i ⁻¹' H i))) atTop (𝓝 0) := by
    have h := hCover.add hBase
    rw [add_zero] at h
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) h
    have hs : D i \ (G i ⁻¹' H i) ⊆ (D i \ (G i ⁻¹' E₀ i)) ∪ (G i ⁻¹' (E₀ i ∆ H i)) := by
      intro x hx
      by_cases h : G i x ∈ E₀ i
      · exact Or.inr (mem_symmDiff.mpr (Or.inl ⟨h,hx.2⟩))
      · exact Or.inl ⟨hx.1,h⟩
    exact ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans_eq
      (congrArg (_ + ·) (hMap i _ ((hE₀ i).symmDiff (hHm i))))
  have hHm₀ : Tendsto (fun i => (μ i).real (G i ⁻¹' H i)) atTop (𝓝 (1/2)) := by
    refine hCut₀.congr' (Eventually.of_forall fun i => ?_)
    exact (hMap i _ (hHm i)).symm
  have hBound := ((hHm₀.sub hDens).add (hOneside.const_mul 2))
  simp only [sub_self,mul_zero,add_zero] at hBound
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) hBound
  have hEq := mass_sandwich (μ i) (D i) (G i ⁻¹' H i) (hDm i) ((hG i) (hHm i))
  linarith only [hEq]

end Diffuse
