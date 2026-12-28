module

public import Chord.TiltIID
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! A finite weighted measure for the ordered pairs and crossing sums.
This gives a moment generating function for the integrated tilt kernel. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Chord

abbrev CrossingTriple := (ℝ × ℝ) × ℝ

def crossingSet (b : ℝ) : Set CrossingTriple :=
  {q | q.1.2 < q.1.1 ∧ q.2 ∈ Set.Ioc (b-q.1.1) (b-q.1.2)}

theorem measurableSet_crossingSet (b : ℝ) : MeasurableSet (crossingSet b) := by
  have h₁ : Measurable (fun q : CrossingTriple => q.1.1) := by fun_prop
  have h₂ : Measurable (fun q : CrossingTriple => q.1.2) := by fun_prop
  exact (measurableSet_lt h₂ h₁).inter
    ((measurableSet_lt (measurable_const.sub h₁) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.sub h₂)))

noncomputable def crossingDensity (q : CrossingTriple) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (q.1.1-q.1.2))

theorem measurable_crossingDensity : Measurable crossingDensity := by
  unfold crossingDensity
  fun_prop

noncomputable def crossingMeasure (μ ρ : Measure ℝ) (b : ℝ) : Measure CrossingTriple :=
  ((((μ.prod μ).prod ρ).restrict (crossingSet b)).withDensity crossingDensity)

instance crossingMeasure_isFinite (μ ρ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (b : ℝ) : IsFiniteMeasure (crossingMeasure μ ρ b) := by
  constructor
  rw [crossingMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _q, (1 : ℝ≥0∞) ∂((μ.prod μ).prod ρ).restrict (crossingSet b) := by
      apply lintegral_mono
      intro q
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (min_le_left ..)
    _ < ∞ := by simp

theorem ae_restrict_crossing_pair_mem (μ ρ : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (b : ℝ) :
    ∀ᵐ q ∂((μ.prod μ).prod ρ).restrict (crossingSet b),
      q.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.1.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h₁ := ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).comp
    (Measure.quasiMeasurePreserving_fst (μ := μ.prod μ) (ν := ρ))).ae hμ
  have h₂ := ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).comp
    (Measure.quasiMeasurePreserving_fst (μ := μ.prod μ) (ν := ρ))).ae hμ
  exact ae_restrict_of_ae (h₁.and h₂)

private theorem integral_crossingIndicator_right (ρ : Measure ℝ) (b : ℝ)
    (F : CrossingTriple → ℝ) (p : ℝ × ℝ) :
    (∫ t, (crossingSet b).indicator (fun q => (q.1.1-q.1.2)*F q) (p,t) ∂ρ) =
      {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q =>
        (q.1-q.2)*(∫ t in Set.Ioc (b-q.1) (b-q.2), F (q,t) ∂ρ)) p := by
  by_cases hp : p.2 < p.1
  · rw [Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 < p.1} from hp)]
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    by_cases ht : t ∈ Set.Ioc (b-p.1) (b-p.2)
    · simp only [Set.indicator_of_mem ht,
        Set.indicator_of_mem (show (p,t) ∈ crossingSet b from ⟨hp,ht⟩)]
    · simp only [Set.indicator_of_notMem ht,
        Set.indicator_of_notMem (show (p,t) ∉ crossingSet b from fun h => ht h.2)]
  · rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 < p.1} from hp), ← integral_zero]
    apply integral_congr_ae
    exact ae_of_all _ fun t => Set.indicator_of_notMem (show (p,t) ∉ crossingSet b from fun h => hp h.1) _

theorem integral_crossingMeasure (μ ρ : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ] (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1)
    (b : ℝ) (F : CrossingTriple → ℝ)
    (hF : IntegrableOn (fun q => (q.1.1-q.1.2)*F q) (crossingSet b) ((μ.prod μ).prod ρ)) :
    let A := {p : ℝ × ℝ | p.2 < p.1}
    let f (p : ℝ × ℝ) := (p.1-p.2)*(∫ t in Set.Ioc (b-p.1) (b-p.2), F (p,t) ∂ρ)
    (∫ q, F q ∂crossingMeasure μ ρ b) = (∫ p in A, f p ∂μ.prod μ) ∧
      IntegrableOn f A (μ.prod μ) := by
  let P := (μ.prod μ).prod ρ
  let E := crossingSet b
  have hE := measurableSet_crossingSet b
  have hc : ∀ᵐ q ∂P.restrict E, (crossingDensity q).toReal = q.1.1-q.1.2 := by
    filter_upwards [ae_restrict_crossing_pair_mem μ ρ hμ b,
      ae_restrict_mem (μ := P) hE] with q hq12 hq
    obtain ⟨hq₁,hq₂⟩ := hq12
    have hl : 0 ≤ q.1.1-q.1.2 := sub_nonneg.mpr (show q.1.2 < q.1.1 from hq.1).le
    have hh : q.1.1-q.1.2 ≤ 1 := by linarith only [hq₁.2,hq₂.1]
    simp [crossingDensity, min_eq_right hh, ENNReal.toReal_ofReal hl]
  let A := {p : ℝ × ℝ | p.2 < p.1}
  let f (p : ℝ × ℝ) := (p.1-p.2)*(∫ t in Set.Ioc (b-p.1) (b-p.2), F (p,t) ∂ρ)
  have hA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have hi := hF.integrable_indicator hE
  refine ⟨?_, ?_⟩
  · unfold crossingMeasure
    rw [integral_withDensity_eq_integral_toReal_smul measurable_crossingDensity
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) F]
    simp only [smul_eq_mul]
    rw [integral_congr_ae (hc.mono fun q hq => by rw [hq]), ← integral_indicator hE,
      integral_prod _ hi, ← integral_indicator hA]
    exact integral_congr_ae (ae_of_all _ (integral_crossingIndicator_right ρ b F))
  · apply (integrable_indicator_iff hA).mp
    exact hi.integral_prod_left.congr (ae_of_all _ (integral_crossingIndicator_right ρ b F))

noncomputable def crossingCoordinate (b m : ℝ) (q : CrossingTriple) : ℝ :=
  q.2+q.1.1+q.1.2-b-m

theorem measurable_crossingCoordinate (b m : ℝ) : Measurable (crossingCoordinate b m) := by
  unfold crossingCoordinate
  fun_prop

theorem ae_restrict_crossingCoordinate_mem (μ ρ : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ρ] (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (b m : ℝ) :
    ∀ᵐ q ∂((μ.prod μ).prod ρ).restrict (crossingSet b),
      crossingCoordinate b m q ∈ Set.Icc (-m) (1-m) := by
  filter_upwards [ae_restrict_crossing_pair_mem μ ρ hμ b,
    ae_restrict_mem (μ := (μ.prod μ).prod ρ) (measurableSet_crossingSet b)]
    with q hq12 hq
  obtain ⟨hq₁,hq₂⟩ := hq12
  have hlo : b-q.1.1 < q.2 := hq.2.1
  have hhi : q.2 ≤ b-q.1.2 := hq.2.2
  exact ⟨by dsimp [crossingCoordinate]; linarith only [hlo, hq₂.1],
    by dsimp [crossingCoordinate]; linarith only [hhi, hq₁.2]⟩

theorem ae_crossingCoordinate_mem (μ ρ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (b m : ℝ) :
    ∀ᵐ q ∂crossingMeasure μ ρ b, crossingCoordinate b m q ∈ Set.Icc (-m) (1-m) :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_crossingCoordinate_mem μ ρ hμ b m)

end Chord
