module

public import Chord.PoissonLawExistence

@[expose] public section

/-! Scale marks below the quota to unit range. -/

open MeasureTheory Set
open scoped MeasureTheory NNReal ENNReal

namespace Chord

open IntensityApproximation

theorem poisson_scale_cutoff {Q ξ : Measure ℝ} [IsProbabilityMeasure Q]
    (hξ : Integrable (fun w : ℝ => w) ξ) {b : ℝ} (hb : 0 < b)
    (hs : ∀ᵐ w ∂ξ, w ∈ Ioc (0 : ℝ) b) (hQ : PoissonSum Q 1 ξ id) :
    ∃ R ζ : Measure ℝ, IsProbabilityMeasure R ∧ Integrable (fun w : ℝ => w) ζ ∧
      (∀ᵐ w ∂ζ, w ∈ Ioc (0 : ℝ) 1) ∧ PoissonSum R 1 ζ id ∧
      moment ζ = moment ξ/b ∧ R.real (Iic 1) = Q.real (Iic b) := by
  let f (w : ℝ) := w/b
  have hf : Measurable f := measurable_id.div_const b
  let ζ := ξ.map f
  let R := Q.map f
  have hRp : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hζ : Integrable (fun w : ℝ => w) ζ := by
    change Integrable id (ξ.map f)
    exact (integrable_map_measure (f := f) aestronglyMeasurable_id hf.aemeasurable).mpr
      (hξ.div_const b)
  have hsζ : ∀ᵐ w ∂ζ, w ∈ Ioc (0 : ℝ) 1 :=
    (ae_map_iff hf.aemeasurable measurableSet_Ioc).mpr
      (hs.mono fun _ h => ⟨div_pos h.1 hb,(div_le_one hb).mpr h.2⟩)
  have hR : PoissonSum R 1 ζ id := by
    refine ⟨measurable_id,?_,fun t ht => ?_⟩
    · exact (ae_map_iff hf.aemeasurable measurableSet_Ici).mpr
        (hQ.2.1.mono fun _ hy => div_nonneg hy hb.le)
    · rw [integral_map hf.aemeasurable (by fun_prop : AEStronglyMeasurable _ _),
        integral_map hf.aemeasurable (by fun_prop : AEStronglyMeasurable _ _)]
      change (∫ w, Real.exp (-t*f w) ∂Q) =
        Real.exp (1 * ∫ w, Real.exp (-t*f w)-1 ∂ξ)
      have he (w : ℝ) : -t*f w = -(t/b)*w := by unfold f; ring
      simp_rw [he]
      exact hQ.2.2 (t/b) (div_nonneg ht hb.le)
  refine ⟨R,ζ,hRp,hζ,hsζ,hR,?_,?_⟩
  · change ∫ w, id w ∂ξ.map f = _
    rw [integral_map hf.aemeasurable aestronglyMeasurable_id]
    exact integral_div _ _
  · rw [map_measureReal_apply hf measurableSet_Iic]
    congr 1
    ext t
    exact div_le_one hb

end Chord
