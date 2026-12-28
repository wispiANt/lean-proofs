module

public import Joined.G4Half.Ball
public import Joined.G4Half.Calculus
public import Joined.G4Half.Contact
public import Joined.G4Half.ContactAux
public import Joined.G4Half.Half
public import Joined.G4Half.HeatCont
public import Joined.G4Half.Normal
public import Joined.G4Half.Score
public import Joined.G4Half.Sets
public import Joined.PriceNoiseDensity
public import Joined.PriceNoiseHeat
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import FixedProof.Close.GaussAux
public import Joined.G4Half.Iso

@[expose] public section

/-!
# Steps (4) and (5) of Theorem 15: a set that gains little by enlargement is close to a half space

`A` is closed and invariant under `-u`, `A'` contains every `a + g` with `a ∈ A`, `g ⊥ u`, `|g| ≤ δ`. If the measures of
`A` and `A'` are close, almost all sections of `A` orthogonal to `u` have measure near `0` or `1`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped RealInnerProductSpace

namespace LastClose

open HalfBound (Phi enlargement_closed)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- the measure of a section of `A` orthogonal to `u` -/
noncomputable def secM (u : E) (A : Set E) (v : ℝ) : ℝ :=
  (stdGaussian ((ℝ ∙ u)ᗮ : Submodule ℝ E)).real {y | v • u + y.1 ∈ A}

lemma secM_nonneg (u : E) (A : Set E) (v : ℝ) : 0 ≤ secM u A v := measureReal_nonneg

lemma secM_le_one (u : E) (A : Set E) (v : ℝ) : secM u A v ≤ 1 := measureReal_le_one

lemma measurable_secM (u : E) {A : Set E} (hA : MeasurableSet A) : Measurable (secM u A) := by
  have hφ : Measurable fun p : ℝ × ((ℝ ∙ u)ᗮ : Submodule ℝ E) => p.1 • u + p.2.1 := by fun_prop
  exact (measurable_measure_prodMk_left (hA.preimage hφ)).ennreal_toReal

lemma integrable_unit {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1) :
    Integrable f (gaussianReal 0 1) :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (h0 v)]; exact h1 v)

lemma integrable_bb (u : E) {A : Set E} (hA : MeasurableSet A) :
    Integrable (fun v => secM u A v * (1 - secM u A v)) (gaussianReal 0 1) := by
  have hm := measurable_secM u hA
  refine integrable_unit (hm.mul (measurable_const.sub hm)) (fun v => ?_) fun v => ?_ <;>
    nlinarith [secM_nonneg u A v, secM_le_one u A v]

/-- the mean of `b (1 - b)` over the sections is bounded by the gain of the enlargement -/
lemma sections_gain {u : E} (hu : ‖u‖ = 1) {A A' : Set E} (hA : IsClosed A) (hA' : IsClosed A') {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsub : ∀ a ∈ A, ∀ g : E, ⟪u, g⟫ = 0 → ‖g‖ ≤ δ → a + g ∈ A') :
    δ * ∫ v, secM u A v * (1 - secM u A v) ∂(gaussianReal 0 1) ≤
      5 * ((stdGaussian E).real A' - (stdGaussian E).real A) := by
  have hm := measurable_secM u hA.measurableSet
  have hm' := measurable_secM u hA'.measurableSet
  have hb := integrable_unit hm (secM_nonneg u A) (secM_le_one u A)
  have hb' := integrable_unit hm' (secM_nonneg u A') (secM_le_one u A')
  have hbb : Integrable (fun v => secM u A v * (1 - secM u A v)) (gaussianReal 0 1) := integrable_bb u hA.measurableSet
  have key : ∀ v, δ * (secM u A v * (1 - secM u A v)) ≤ 5 * (secM u A' v - secM u A v) := fun v => by
    have hcl : IsClosed {y : ((ℝ ∙ u)ᗮ : Submodule ℝ E) | v • u + y.1 ∈ A} :=
      hA.preimage (continuous_const.add continuous_subtype_val)
    have h1 := enlargement_closed hcl hδ hδ1
    rw [measureReal_sdiff (Metric.self_subset_cthickening _) hcl.measurableSet] at h1
    have h2 : (stdGaussian ((ℝ ∙ u)ᗮ : Submodule ℝ E)).real
        (Metric.cthickening δ {y : ((ℝ ∙ u)ᗮ : Submodule ℝ E) | v • u + y.1 ∈ A}) ≤ secM u A' v := by
      refine measureReal_mono fun y hy => ?_
      rcases ({y : ((ℝ ∙ u)ᗮ : Submodule ℝ E) | v • u + y.1 ∈ A}).eq_empty_or_nonempty with he | hne
      · rw [he, Metric.cthickening_empty] at hy; exact hy.elim
      obtain ⟨z, hz, hd⟩ := hcl.exists_infDist_eq_dist hne y
      have h3 : dist y z ≤ δ := by
        rw [← hd]
        exact ENNReal.toReal_le_of_le_ofReal hδ.le (Metric.mem_cthickening_iff.1 hy)
      have h4 := hsub _ hz (y - z).1 ((y - z).2 u (Submodule.mem_span_singleton_self u))
        (by rw [dist_eq_norm] at h3; exact h3)
      have h5 : v • u + z.1 + (y - z).1 = v • u + y.1 := by rw [Submodule.coe_sub]; abel
      rw [h5] at h4; exact h4
    change 1 / 5 * δ * (secM u A v * (1 - secM u A v)) ≤ _ - secM u A v at h1
    linarith
  have h1 := integral_mono (hbb.const_mul δ) ((hb'.sub hb).const_mul 5) key
  rw [integral_const_mul, integral_const_mul, integral_sub' hb' hb] at h1
  have e1 : (stdGaussian E).real A = ∫ v, secM u A v ∂(gaussianReal 0 1) := stdGaussian_real_split hu hA.measurableSet
  have e2 : (stdGaussian E).real A' = ∫ v, secM u A' v ∂(gaussianReal 0 1) :=
    stdGaussian_real_split hu hA'.measurableSet
  rw [e1, e2]; exact h1

/-- **Steps (4), (5).** No condition on the size of the gain is needed. -/
theorem sections_close {u : E} (hu : ‖u‖ = 1) {A A' : Set E} (hA : IsClosed A) (hA' : IsClosed A') {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsub : ∀ a ∈ A, ∀ g : E, ⟪u, g⟫ = 0 → ‖g‖ ≤ δ → a + g ∈ A')
    (hinv : ∀ a ∈ A, ∀ s : ℝ, 0 ≤ s → a + s • (-u) ∈ A) (c : ℝ) :
    (stdGaussian E).real (symmDiff A {g | ⟪u, g⟫ ≤ c}) ≤
      20 / δ * ((stdGaussian E).real A' - (stdGaussian E).real A) + |(stdGaussian E).real A - Phi c| := by
  have hgain := sections_gain hu hA hA' hδ hδ1 hsub
  have hanti : Antitone (secM u A) := fun v₁ v₂ hle => measureReal_mono fun y hy => by
    have h1 := hinv _ hy (v₂ - v₁) (sub_nonneg.2 hle)
    have h2 : v₂ • u + y.1 + (v₂ - v₁) • (-u) = v₁ • u + y.1 := by module
    rw [h2] at h1; exact h1
  have hm := hanti.measurable
  set S : Set ℝ := {v | 1 / 2 ≤ secM u A v} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const hm
  have hSl : IsLowerSet S := fun a b hba ha => le_trans ha (hanti hba)
  have hin : Measurable fun g : E => ⟪u, g⟫ := (continuous_const.inner continuous_id).measurable
  set T : Set E := {g | ⟪u, g⟫ ∈ S} with hT
  set H : Set E := {g | ⟪u, g⟫ ≤ c} with hH
  have hTm : MeasurableSet T := hin hSm
  have hHm : MeasurableSet H := hin measurableSet_Iic
  have hAm := hA.measurableSet
  -- `A` is close to `T`
  have h1 : (stdGaussian E).real (symmDiff A T) ≤ 2 * ∫ v, secM u A v * (1 - secM u A v) ∂(gaussianReal 0 1) := by
    have e1 : (stdGaussian E).real (symmDiff A T) = ∫ v, secM u (symmDiff A T) v ∂(gaussianReal 0 1) :=
      stdGaussian_real_split hu (hAm.symmDiff hTm)
    rw [e1, ← integral_const_mul]
    refine integral_mono (integrable_unit (measurable_secM u (hAm.symmDiff hTm)) (secM_nonneg _ _) (secM_le_one _ _))
      ((integrable_bb u hAm).const_mul 2) fun v => ?_
    have hiu : ∀ y : ((ℝ ∙ u)ᗮ : Submodule ℝ E), ⟪u, v • u + y.1⟫ = v := fun y => by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
        y.2 u (Submodule.mem_span_singleton_self u)]; ring
    have h0 := secM_nonneg u A v
    have h1 := secM_le_one u A v
    by_cases hv : v ∈ S
    · have e2 : secM u (symmDiff A T) v = 1 - secM u A v := by
        have : {y : ((ℝ ∙ u)ᗮ : Submodule ℝ E) | v • u + y.1 ∈ symmDiff A T} = {y | v • u + y.1 ∈ A}ᶜ := by
          ext y; simp only [mem_symmDiff, mem_ofPred_eq, hT, hiu, mem_compl_iff]; tauto
        have hms : MeasurableSet {y : ((ℝ ∙ u)ᗮ : Submodule ℝ E) | v • u + y.1 ∈ A} :=
          (hA.preimage (continuous_const.add continuous_subtype_val)).measurableSet
        rw [secM, this, probReal_compl_eq_one_sub hms]; rfl
      rw [e2]
      have : 1 / 2 ≤ secM u A v := hv
      nlinarith
    · have e2 : secM u (symmDiff A T) v = secM u A v := by
        have : {y : ((ℝ ∙ u)ᗮ : Submodule ℝ E) | v • u + y.1 ∈ symmDiff A T} = {y | v • u + y.1 ∈ A} := by
          ext y; simp only [mem_symmDiff, mem_ofPred_eq, hT, hiu]; tauto
        rw [secM, this]; rfl
      rw [e2]
      have : secM u A v < 1 / 2 := not_le.1 hv
      nlinarith
  -- `T` and `H` are nested
  have h2 : (stdGaussian E).real (symmDiff T H) = |(stdGaussian E).real T - (stdGaussian E).real H| := by
    rcases hSl.total (IsLowerSet.Iic c) with h | h
    · have hs : T ⊆ H := fun g hg => h hg
      rw [symmDiff_of_le hs, measureReal_sdiff hs hTm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (measureReal_mono hs))]
    · have hs : H ⊆ T := fun g hg => h hg
      rw [symmDiff_of_ge hs, measureReal_sdiff hs hHm, abs_of_nonneg (sub_nonneg.2 (measureReal_mono hs))]
  have h3 : |(stdGaussian E).real T - (stdGaussian E).real A| ≤ (stdGaussian E).real (symmDiff A T) := by
    rw [abs_sub_comm]
    exact abs_measureReal_sub_le_measureReal_symmDiff hAm.nullMeasurableSet hTm.nullMeasurableSet
  have h4 : (stdGaussian E).real (symmDiff A H) ≤
      (stdGaussian E).real (symmDiff A T) + (stdGaussian E).real (symmDiff T H) :=
    (measureReal_mono (symmDiff_triangle A T H)).trans (measureReal_union_le _ _)
  have h5 : (stdGaussian E).real H = Phi c := stdGaussian_real_inner_Iic hu c
  have h6 := abs_sub_le ((stdGaussian E).real T) ((stdGaussian E).real A) (Phi c)
  have h7 : ∫ v, secM u A v * (1 - secM u A v) ∂(gaussianReal 0 1) ≤
      5 / δ * ((stdGaussian E).real A' - (stdGaussian E).real A) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  have h8 : 20 / δ * ((stdGaussian E).real A' - (stdGaussian E).real A) =
    4 * (5 / δ * ((stdGaussian E).real A' - (stdGaussian E).real A)) := by ring
  rw [h5] at h2
  rw [h8]; linarith

end LastClose
