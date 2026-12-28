module

public import Joined.WindowMerge.GaussianReadLimit
public import Joined.WindowMerge.SplitScoreAgreement

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology BoundedContinuousFunction
namespace WindowMerge
theorem gaussian_pair_sum_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (W : ∀ n, Ω n → ℝ × ℝ)
    (hw : ∀ n, Measurable (W n)) (a b : ℝ≥0) (s t : ℝ)
    (hl : Tendsto (fun n => (μ n).map (W n)) atTop
      (𝓝 (⟨(gaussianReal s a).prod (gaussianReal t b),inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)))) :
    Tendsto (fun n => (μ n).map (fun x => (W n x).1+(W n x).2)) atTop
      (𝓝 (⟨gaussianReal (s+t) (a+b),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have hf : Continuous (fun x : ℝ × ℝ => x.1+x.2) := continuous_fst.add continuous_snd
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl hf
  convert h using 1
  · funext n
    apply Subtype.ext
    exact (Measure.map_map hf.measurable (hw n)).symm
  · congr 1
    apply Subtype.ext
    exact gaussianReal_conv_gaussianReal.symm

private theorem tight_projection {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (W : ∀ n, Ω n → ℝ × ℝ)
    (hw : ∀ n, Measurable (W n)) (ν : ProbabilityMeasure (ℝ × ℝ))
    (hl : Tendsto (fun n => (μ n).map (W n)) atTop (𝓝 ν))
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ n in atTop, (μ n : Measure (Ω n)).real {x | R < |f (W n x)|} ≤ ε := by
  let g (k : ℕ) (z : ℝ × ℝ) := min 1 (|f z|/((k:ℝ)+1))
  have hg (k) : Continuous (g k) := by unfold g; fun_prop
  have h₀ (k z) : 0 ≤ g k z := by unfold g; positivity
  have hb (k z) : ‖g k z‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (h₀ k z)]; exact min_le_left _ _
  have hc : Tendsto (fun k => ∫ z, g k z ∂(ν : Measure (ℝ × ℝ))) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := (ν : Measure (ℝ × ℝ)))
      (fun _ => (1:ℝ)) (fun k => (hg k).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ (hb k))
      (f := fun _ => 0) (ae_of_all _ fun z => by
        have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
          tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
        simpa [g] using (tendsto_const_nhds (x := (1:ℝ))).min
          ((tendsto_const_nhds (x := |f z|)).div_atTop ht))
    simpa using h
  obtain ⟨k,hk⟩ := (hc.eventually_lt_const hε).exists
  let G := BoundedContinuousFunction.ofNormedAddCommGroup (g k) (hg k) 1 (hb k)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl) G
  refine ⟨(k:ℝ)+1,?_⟩
  filter_upwards [h.eventually_lt_const hk] with n hn
  rw [show ((μ n).map (W n) : Measure (ℝ × ℝ)) = (μ n : Measure (Ω n)).map (W n) from rfl,
    integral_map (hw n).aemeasurable G.continuous.measurable.aestronglyMeasurable] at hn
  have hi : Integrable (fun x => G (W n x)) (μ n : Measure (Ω n)) :=
    (integrable_const (1:ℝ)).mono' (G.continuous.measurable.comp (hw n)).aestronglyMeasurable
      (ae_of_all _ fun x => hb k _)
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => h₀ k (W n x)) hi 1
  rw [one_mul] at hm
  refine (measureReal_mono ?_).trans (hm.trans hn.le)
  intro x hx
  exact le_min le_rfl ((le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr (by simpa using le_of_lt hx))

open scoped NNReal in
open ProbabilityTheory Filter Topology in
theorem gaussian_split_agreement {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n))
    (A B W : ∀ n, Ω n → ℝ) (s₀ : ℝ) (a b : ℝ≥0) (hpos : a+b ≠ 0)
    (X Y : ∀ n, ℝ → Ω n → ℝ) (P Q : ∀ n, ℝ → Ω n → Prop) (S : ∀ n, Ω n → Prop)
    (hAB : ∀ n, Measurable (fun x => (A n x,B n x)))
    (hl : Tendsto (fun n => (μ n).map (fun x => (A n x,B n x))) atTop
      (𝓝 (⟨(gaussianReal 0 a).prod (gaussianReal 0 b),inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))))
    (hw : ∀ δ > 0, Tendsto (fun n => (μ n : Measure (Ω n)).real
      {x | δ < |W n x-(A n x+B n x-s₀)|}) atTop (𝓝 0))
    (hx : ∀ s, ∀ δ > 0, Tendsto (fun n => (μ n : Measure (Ω n)).real
      {x | δ < |X n s x-(A n x-s)|}) atTop (𝓝 0))
    (hy : ∀ s, ∀ δ > 0, Tendsto (fun n => (μ n : Measure (Ω n)).real
      {x | δ < |Y n s x-(B n x-s₀+s)|}) atTop (𝓝 0))
    (hp : ∀ s, Tendsto (fun n => (μ n : Measure (Ω n)).real {x | ¬ (P n s x ↔ 0 ≤ X n s x)}) atTop (𝓝 0))
    (hq : ∀ s, Tendsto (fun n => (μ n : Measure (Ω n)).real {x | ¬ (Q n s x ↔ 0 ≤ Y n s x)}) atTop (𝓝 0))
    (hcut : ∀ s, ∀ᶠ n in atTop, ∀ x, (P n s x → Q n s x → S n x) ∧
      (S n x → P n s x ∨ Q n s x)) :
    Tendsto (fun n => (μ n : Measure (Ω n)).real {x | ¬ (S n x ↔ 0 ≤ W n x)}) atTop (𝓝 0) := by
  let Z (n) (x) := (A n x,B n x)
  refine split_score_agreement (fun n => (μ n : Measure (Ω n))) A B W s₀ X Y P Q S
    (tight_projection μ Z hAB _ hl (fun z => (z.1-z.2+s₀)/2) (by fun_prop)) ?_ hw hx hy hp hq hcut
  have h := gaussian_pair_sum_limit μ Z hAB a b 0 0 hl
  have hf : Continuous (fun x : ℝ => x-s₀) := continuous_id.sub continuous_const
  have hlim : Tendsto (fun n => (μ n).map (fun x => A n x+B n x-s₀)) atTop
      (𝓝 (⟨gaussianReal (-s₀) (a+b),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    convert ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hf using 1
    · funext n
      apply Subtype.ext
      exact (Measure.map_map hf.measurable ((hAB n).fst.add (hAB n).snd)).symm
    · congr 1
      apply Subtype.ext
      change gaussianReal (-s₀) (a+b) = Measure.map _ (gaussianReal (0+0) (a+b))
      rw [gaussianReal_map_sub_const,zero_add,zero_sub]
  intro ε hε
  let C := 2*(Real.sqrt (2*Real.pi*(a+b:ℝ≥0)))⁻¹+1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨ε/C,by positivity,?_⟩
  filter_upwards [gaussian_interval_eventually μ (fun n x => A n x+B n x-s₀)
    (fun n => ((hAB n).fst.add (hAB n).snd).sub_const _) _ _ hpos hlim (ε/C) (by positivity)] with n hn
  refine (measureReal_mono ?_).trans (hn.trans_eq (show C*(ε/C) = ε by field_simp))
  exact fun x hx => abs_le.mp hx
end WindowMerge
