module

public import Joined.WindowMerge.CoupledLawTranslation
public import Joined.WindowMerge.GaussianSplitAgreement

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal
namespace WindowMerge
set_option maxHeartbeats 1000000 in
open scoped NNReal in
open ProbabilityTheory Filter Topology in
theorem child_split_agreement {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (a b : ℝ≥0) (hpos : a+b ≠ 0)
    (A B X : ∀ n, Ω n → ℝ) (Y W F : ∀ n, Ω n → ℝ → ℝ)
    (hAB : ∀ n, Measurable (fun x => (A n x,B n x)))
    (hl : Tendsto (fun n => (μ n).map (fun x => (A n x,B n x))) atTop
      (𝓝 (⟨(gaussianReal 0 a).prod (gaussianReal 0 b),inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))))
    (hW : ∀ n z, Measurable (fun x => W n x z)) :
    let ν (n : ℕ) := (μ n : Measure (Ω n))
    (∀ n, ∀ᵐ x ∂ν n, Monotone (fun s => s+Y n x s)) →
    (∀ z, ∀ δ > 0, Tendsto (fun n => (ν n).real
      {x | δ < |W n x z-(A n x+B n x-z)|}) atTop (𝓝 0)) →
    (∀ s, ∀ δ > 0, Tendsto (fun n => (ν n).real
      {x | δ < |F n x s-(A n x-s)|}) atTop (𝓝 0)) →
    (∀ s, Tendsto (fun n => (ν n).real {x | ¬ (s ≤ X n x ↔ 0 ≤ F n x s)}) atTop (𝓝 0)) →
    (∀ s t, Tendsto (fun n => (ν n).real
      {x | ¬ (t ≤ Y n x s ↔ 0 ≤ W n x (s+t)-F n x s)}) atTop (𝓝 0)) →
    ∀ z, Tendsto (fun n => (ν n).real
      {x | ¬ (z ≤ X n x+Y n x (X n x) ↔ 0 ≤ W n x z)}) atTop (𝓝 0) ∧
      Tendsto (fun n => (μ n).map (fun x => W n x z)) atTop
        (𝓝 (⟨gaussianReal (-z) (a+b),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  intro ν hm hw hf hx hy z
  classical
  haveI (n : ℕ) : IsProbabilityMeasure (ν n) :=
    inferInstanceAs (IsProbabilityMeasure (μ n : Measure (Ω n)))
  let S := fun n x => z ≤ X n x+Y n x (X n x)
  let Q := fun n s x => if Monotone (fun u => u+Y n x u) then z-s ≤ Y n x s else S n x
  constructor
  · refine gaussian_split_agreement μ A B (fun n x => W n x z) z a b hpos
      (fun n s x => F n x s) (fun n s x => W n x z-F n x s) (fun n s x => s ≤ X n x)
      Q S hAB hl (hw z) hf ?_ hx ?_ ?_
    · intro s δ hδ
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
        (probability_union_zero ν _ _ (hw z (δ/2) (by positivity)) (hf s (δ/2) (by positivity)))
      intro x h
      simp only [mem_ofPred_eq,mem_union] at *
      by_contra! he
      linarith [(abs_le.mp he.1).1,(abs_le.mp he.1).2,(abs_le.mp he.2).1,(abs_le.mp he.2).2,
        show |W n x z-F n x s-(B n x-z+s)| ≤ δ from abs_le.mpr
          ⟨by linarith [(abs_le.mp he.1).1,(abs_le.mp he.2).2],
           by linarith [(abs_le.mp he.1).2,(abs_le.mp he.2).1]⟩]
    · intro s
      refine (hy s (z-s)).congr' (Eventually.of_forall fun n => measureReal_congr ?_)
      filter_upwards [hm n] with x h
      simp [Q,h,show s+(z-s) = z by ring]
    · intro s
      refine Eventually.of_forall fun n x => ?_
      by_cases h : Monotone (fun u => u+Y n x u)
      · simp only [Q,h,ite_true,S]
        constructor
        · intro hs ht
          linarith [show s+Y n x s ≤ X n x+Y n x (X n x) from h hs]
        intro hs
        by_cases h' : s ≤ X n x
        · exact Or.inl h'
        exact Or.inr (by linarith [show X n x+Y n x (X n x) ≤ s+Y n x s from h (le_of_not_ge h')])
      simp [Q,h]; exact Or.inr
  refine weak_limit_of_coupled_displacements μ (fun n x => W n x z)
    (fun n x => A n x+B n x-z) (fun n => hW n z)
    (fun n => ((hAB n).fst.add (hAB n).snd).sub_const _) _ ?_ ?_
  · intro δ hδ
    by_cases ht : δ = ⊤
    · simp [ht,edist_ne_top]
    have hd := ENNReal.toReal_pos hδ.ne' ht
    have hu := (ENNReal.continuous_ofReal.tendsto 0).comp (hw z (δ.toReal/2) (by positivity))
    rw [ENNReal.ofReal_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => zero_le) (fun n => ?_)
    simp only [Function.comp_apply,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply measure_mono
    intro x h
    have he := ENNReal.toReal_mono (edist_ne_top _ _) h
    rw [← dist_edist,Real.dist_eq] at he
    exact (half_lt_self hd).trans_le he
  have h := gaussian_pair_sum_limit μ (fun n x => (A n x,B n x)) hAB a b 0 0 hl
  have hc : Continuous (fun x : ℝ => x-z) := continuous_id.sub continuous_const
  convert ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hc using 1
  · funext n
    apply Subtype.ext
    exact (Measure.map_map hc.measurable ((hAB n).fst.add (hAB n).snd)).symm
  · congr 1
    apply Subtype.ext
    change gaussianReal (-z) (a+b) = Measure.map _ (gaussianReal (0+0) (a+b))
    rw [gaussianReal_map_sub_const,zero_add,zero_sub]
end WindowMerge
