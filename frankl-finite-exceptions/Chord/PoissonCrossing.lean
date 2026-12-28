module

public import Chord.PoissonSizeBias
public import Chord.PoissonOptimumContact

@[expose] public section

open MeasureTheory Set
open scoped MeasureTheory

namespace Chord

def poissonCrossingSet (b : ℝ) : Set (ℝ × ℝ) :=
  {y | b-y.1 < y.2 ∧ y.2 ≤ b}

theorem measurableSet_poissonCrossingSet (b : ℝ) : MeasurableSet (poissonCrossingSet b) :=
  (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)

noncomputable def poissonCrossing (P ν : Measure ℝ) (b : ℝ) : Measure (ℝ × ℝ) :=
  ((sizeWeighted ν).prod P).restrict (poissonCrossingSet b)

theorem poissonCrossing_finite {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, 0 ≤ w) (b : ℝ) :
    IsFiniteMeasure (poissonCrossing P ν b) := by
  let := sizeWeighted_finite hs hν
  unfold poissonCrossing
  infer_instance

theorem poissonCrossing_mass {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, 0 ≤ w) (b : ℝ) :
    (poissonCrossing P ν b).real univ = ∫ w, w*(P.real (Iic b)-shiftedCutoff P b w) ∂ν := by
  let N := sizeWeighted ν
  let A := poissonCrossingSet b
  let := sizeWeighted_finite hs hν
  have hA := measurableSet_poissonCrossingSet b
  have hI : Integrable (A.indicator (fun _ => (1 : ℝ))) (N.prod P) :=
    (integrable_const _).indicator hA
  have he : (poissonCrossing P ν b).real univ =
      ∫ w, P.real (Ioc (b-w) b) ∂N := by
    change (poissonCrossing P ν b univ).toReal = _
    rw [poissonCrossing,Measure.restrict_apply_univ]
    change (N.prod P).real A = _
    rw [show (N.prod P).real A = (N.prod P).real A • (1 : ℝ) by simp,
      ← setIntegral_const,← integral_indicator hA,integral_prod _ hI]
    apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    change (∫ x, A.indicator (fun _ => (1 : ℝ)) (w,x) ∂P) = _
    have hE : (fun x : ℝ => A.indicator (fun _ => (1 : ℝ)) (w,x)) =
        (Ioc (b-w) b).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ Ioc (b-w) b <;>
        simp [hx,show ((w,x) ∈ A ↔ x ∈ Ioc (b-w) b) from Iff.rfl]
    rw [hE,integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_one]
  rw [he,sizeWeighted_integral ν hs]
  apply integral_congr_ae
  filter_upwards [hs] with w hw
  have h : P.real (Ioc (b-w) b) = P.real (Iic b)-P.real (Iic (b-w)) := by
    rw [← Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr (sub_le_self b hw)) measurableSet_Iic]
  change w*P.real (Ioc (b-w) b) = w*(P.real (Iic b)-P.real (Iic (b-w)))
  rw [h]

theorem poissonCrossing_mass_of_contact {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, 0 ≤ w) {b L : ℝ}
    (hcontact : ∀ᵐ w ∂ν, shiftedCutoff P b w = P.real (Iic b)-L*w) :
    (poissonCrossing P ν b).real univ = L*∫ w, w^2 ∂ν := by
  rw [poissonCrossing_mass hν hs,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hcontact] with w hw
  rw [hw]
  ring

theorem poissonCrossing_overshoot_bounds {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (b : ℝ) :
    ∀ᵐ y ∂poissonCrossing P ν b, 0 < y.2-b+y.1 ∧ y.2-b+y.1 ≤ y.1 ∧ y.1 ≤ 1 := by
  let N := sizeWeighted ν
  have hN : ∀ᵐ w ∂N, w ∈ Ioc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le hs
  have hfst : ∀ᵐ y ∂N.prod P, y.1 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst : QuasiMeasurePreserving Prod.fst (N.prod P) N).ae hN
  have hc := ae_restrict_mem (μ := N.prod P) (measurableSet_poissonCrossingSet b)
  filter_upwards [ae_restrict_of_ae hfst,hc] with y hy hm
  exact ⟨by linarith only [hm.1],by linarith only [hm.2],hy.2⟩

end Chord
