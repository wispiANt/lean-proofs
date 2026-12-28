module

public import Chord.IndependentLossDimension
public import Chord.IndependentWeightedBernoulli

@[expose] public section

/-! Pass two-point laws to their Bernoulli success parameters and range
lengths. The deterministic shifts preserve acceptance and (for c ≥ 1)
weakly increase the deficit. -/

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

theorem exists_independent_weighted_ranges {d : ℕ} {m : Fin d → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (hμ : ∀ i, (μ i).TwoPoint) :
    ∃ (l u : Fin d → ℝ) (p : Fin d → I)
      (hw : ∀ i, u i-l i ∈ Icc (0 : ℝ) 1),
      (∀ i, l i ∈ Icc (0 : ℝ) 1 ∧ u i ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, m i = l i+(p i : ℝ)*(u i-l i)) ∧
      (∀ b : ℝ, independentLowerTail μ b =
        independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) (b-∑ i, l i)) ∧
      ((∀ i, u i-l i = 1) → ∀ i, (μ i).Bernoulli) := by
  classical
  choose l u q hl hu hj hq hmeasure hm using fun i => (μ i).exists_twoPointForm (hμ i)
  let p (i : Fin d) : I := ⟨q i,(q i).2,hq i⟩
  have hW (i : Fin d) : u i-l i ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hj i),(sub_le_self _ (hl i).1).trans (hu i).2⟩
  have hsupport (i : Fin d) : ∀ᵐ y ∂(μ i).measure, y ∈ Icc (l i) (u i) := by
    rw [hmeasure i,twoPointLaw]
    exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp [hj i]) _,
      Measure.ae_smul_measure (by simp [hj i]) _⟩
  refine ⟨l,u,p,hW,fun i => ⟨hl i,hu i⟩,fun i => ?_,fun b => ?_,fun h1 i => ?_⟩
  · have h := hm i
    change m i = l i+(q i : ℝ)*(u i-l i)
    linarith only [h]
  · rw [independentLowerTail_shiftDown μ hsupport (fun i => (hW i).2)]
    have hM (i : Fin d) : ((μ i).shiftDown (hsupport i) (hW i).2).measure =
        (weightedBernoulliUnit (p i) (hW i)).measure := by
      change (μ i).measure.map (fun y => y-l i) = Ber(u i-l i,0,p i)
      rw [hmeasure i,shifted_twoPointLaw,← twoPointLaw_eq_bernoulli]
      rfl
    unfold independentLowerTail
    simp_rw [hM]
  · have hl₀ : l i = 0 := by linarith only [(hl i).1,(hu i).2,h1 i]
    have hu₁ : u i = 1 := by linarith only [hl₀,h1 i]
    unfold UnitLaw.Bernoulli
    rw [hmeasure i,hl₀,hu₁,twoPointLaw]
    exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp) _,
      Measure.ae_smul_measure (by simp) _⟩

theorem independent_range_deficit_ge {d : ℕ} {m l r : Fin d → ℝ} {c b : ℝ}
    (hc : 1 ≤ c) (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i = l i+r i) :
    (∑ i, m i)-c*b ≤ (∑ i, r i)-c*(b-∑ i, l i) := by
  have hs : 0 ≤ ∑ i, l i := Finset.sum_nonneg fun i _ => hl i
  simp only [hm,Finset.sum_add_distrib]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc) hs]

end Chord
