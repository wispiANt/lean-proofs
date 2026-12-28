module

public import Chord.IndependentTranslate
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section

/-! Realize every change of the range vector on a common independent
Bernoulli product. Set inclusion of the accepted subsets then gives
the required monotonicity of acceptance in the range linear program. -/

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped MeasureTheory NNReal ENNReal

namespace Chord

theorem twoPointLaw_eq_bernoulli (l u : ℝ) (p : I) :
    twoPointLaw l u (toNNReal p) = Ber(u,l,p) := by
  rw [twoPointLaw,bernoulliMeasure_def,add_comm]
  congr 2
  apply NNReal.eq
  rw [NNReal.coe_sub]
  · rfl
  · exact p.2.2

noncomputable def weightedBernoulliUnit (p : I) {w : ℝ} (hw : w ∈ Icc 0 1) :
    UnitLaw ((p : ℝ)*w) := by
  have hp : toNNReal p ≤ 1 := p.2.2
  refine ⟨Ber(w,0,p),inferInstance,?_ ,?_⟩
  · rw [← twoPointLaw_eq_bernoulli,twoPointLaw]
    exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp) _,
      Measure.ae_smul_measure (by simpa using hw) _⟩
  · rw [← twoPointLaw_eq_bernoulli,twoPointLaw_integral 0 w _ hp]
    simp

private theorem pi_bernoulli_bits {d : ℕ} (p : Fin d → I) :
    ∀ᵐ y ∂Measure.pi (fun i => Ber((1 : ℝ),0,p i)), ∀ i, y i = 0 ∨ y i = 1 := by
  apply ae_all_iff.mpr
  intro i
  let P (j : Fin d) := Ber((1 : ℝ),0,p j)
  have he : MeasurePreserving (Function.eval i) (Measure.pi P) (P i) := measurePreserving_eval P i
  have hs : ∀ᵐ x ∂P i, x = 0 ∨ x = 1 := by
    rw [show P i = Ber((1 : ℝ),0,p i) from rfl,bernoulliMeasure_def]
    exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp) _,
      Measure.ae_smul_measure (by simp) _⟩
  exact he.quasiMeasurePreserving.ae hs

theorem weightedBernoulli_lowerTail {d : ℕ} (p : Fin d → I) {w : Fin d → ℝ}
    (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b =
      (Measure.pi fun i => Ber((1 : ℝ),0,p i)).real
        {y : Fin d → ℝ | ∑ i, w i*y i ≤ b} := by
  let μ (i : Fin d) := Ber((1 : ℝ),0,p i)
  let F (y : Fin d → ℝ) (i : Fin d) := w i*y i
  let A := {y : Fin d → ℝ | ∑ i, y i ≤ b}
  have hA : MeasurableSet A := measurableSet_le (measurable_iidSum d) measurable_const
  have hf (i : Fin d) : Measurable (fun y : ℝ => w i*y) := by fun_prop
  have hF : Measurable F := Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  have hmap (i : Fin d) : (μ i).map (fun y => w i*y) = Ber(w i,0,p i) := by
    simp [μ]
  let (i : Fin d) : IsProbabilityMeasure ((μ i).map (fun y => w i*y)) := by
    rw [hmap]
    infer_instance
  have he : (Measure.pi μ).map F = Measure.pi (fun i => Ber(w i,0,p i)) := by
    rw [show (Measure.pi μ).map F = Measure.pi (fun i => (μ i).map (fun y => w i*y)) from
      Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
    simp_rw [hmap]
  change (Measure.pi (fun i => Ber(w i,0,p i))).real A = (Measure.pi μ).real (F ⁻¹' A)
  rw [← he,map_measureReal_apply hF hA]

theorem weightedBernoulli_lowerTail_mono_accepted {d : ℕ} (p : Fin d → I)
    {w v : Fin d → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1)
    {b z : ℝ} (h : ∀ s : Finset (Fin d), (∑ i ∈ s, w i) ≤ b → (∑ i ∈ s, v i) ≤ z) :
    independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b ≤
    independentLowerTail (fun i => weightedBernoulliUnit (p i) (hv i)) z := by
  classical
  rw [weightedBernoulli_lowerTail,weightedBernoulli_lowerTail]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [pi_bernoulli_bits p] with y hy
  intro hb
  let s := Finset.univ.filter (fun i => y i = 1)
  have he (u : Fin d → ℝ) : (∑ i, u i*y i) = ∑ i ∈ s, u i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases hy i with hi | hi <;> simp [hi]
  change (∑ i, w i*y i) ≤ b at hb
  change (∑ i, v i*y i) ≤ z
  rw [he] at hb ⊢
  exact h s hb

end Chord
