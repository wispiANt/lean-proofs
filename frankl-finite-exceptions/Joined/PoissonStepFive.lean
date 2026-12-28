module

public import Joined.ExponentEnvelope
public import Joined.PoissonWeighted
public import Joined.PoissonWeights

@[expose] public section

/-! Combining the tilted mass inequalities with the strict exponent envelope.
The hypotheses express (5.4) and the analytic conditions for integration by parts. -/

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

namespace Diffuse

def tiltPrimitive (κ : Measure ℝ) (sign y : ℝ) : ℝ :=
  1 - Real.exp (-poissonExponent κ (sign * y))

def tiltWeight (sign d : ℝ) : ℝ → ℝ :=
  positiveTiltWeight (if sign = 1 then d else 1 - d)

def tiltWeightDeriv (sign d : ℝ) : ℝ → ℝ :=
  positiveTiltWeightDeriv (if sign = 1 then d else 1 - d)

structure TiltIntegralConditions (sign d : ℝ) (K K' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ y ∈ Ioi 0, HasDerivAt K (K' y) y
  intWeightDerivative : IntegrableOn (fun y => tiltWeight sign d y * K' y) (Ioi 0)
  intDerivativeWeight : IntegrableOn (fun y => tiltWeightDeriv sign d y * K y) (Ioi 0)
  zeroLimit : Tendsto (fun y => tiltWeight sign d y * K y) (𝓝[>] 0) (𝓝 0)
  infinityLimit : Tendsto (fun y => tiltWeight sign d y * K y) atTop (𝓝 0)

/-- Step 5 takes the tilted comparison (5.4) to the extremizer conclusion.
The analytic hypotheses state the integrability and boundary conditions needed
to apply integration by parts to the actual and unit-jump exponents. -/
theorem poisson_step_five (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hsupp : κ (Icc (-1 : ℝ) 1)ᶜ = 0) (d p L : ℝ) (hd : 0 < d)
    (hd₂ : d ≤ Real.log 2) (hL : 0 < L) (hp : Real.exp (-d) ≤ p) (hp₁ : p ≤ 1)
    (hdV : d ≤ (κ univ).toReal)
    (Kpos' Kneg' : ℝ → ℝ)
    (hKpos : TiltIntegralConditions 1 d (tiltPrimitive κ 1) Kpos')
    (hKneg : TiltIntegralConditions (-1) d (tiltPrimitive κ (-1)) Kneg')
    (hUpos : TiltIntegralConditions 1 d
      (fun y => 1 - Real.exp (-positiveUnitExponent (κ univ).toReal y))
      (positiveUnitTiltDeriv (κ univ).toReal))
    (hUneg : TiltIntegralConditions (-1) d
      (fun y => 1 - Real.exp (-negativeUnitExponent (κ univ).toReal y))
      (negativeUnitTiltDeriv (κ univ).toReal))
    (hmassPos : p / L ≤ ∫ y in Ioi (0 : ℝ), tiltWeight 1 d y * Kpos' y)
    (hmassNeg : (∫ y in Ioi (0 : ℝ), tiltWeight (-1) d y * Kneg' y) ≤ (1 - p) / L) :
    p = Real.exp (-d) ∧ κ = (ENNReal.ofReal d) • Measure.dirac 1 := by
  let V := (κ univ).toReal
  have hV : 0 < V := hd.trans_le hdV
  have hlog : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    norm_num at h
    exact h
  have hd₁ : d < 1 := hd₂.trans_lt hlog
  have hweight {sign : ℝ} (y : ℝ) (hy : y ∈ Ioi 0) :
      HasDerivAt (tiltWeight sign d) (tiltWeightDeriv sign d y) y :=
    positiveTiltWeight_hasDerivAt _ _ hy
  have hweightNeg {sign : ℝ} (y : ℝ) (hy : y ∈ Ioi 0) : tiltWeightDeriv sign d y < 0 :=
    positiveTiltWeightDeriv_neg _ _ (by split <;> linarith) hy
  have hcompPos (y : ℝ) (hy : y ∈ Ioi 0) :
      tiltPrimitive κ 1 y ≤ 1 - Real.exp (-positiveUnitExponent V y) := by
    have h := (poissonExponent_tilt_envelope κ hsupp y (show 0 < y from hy).le).1
    simp only [tiltPrimitive, one_mul, positiveUnitExponent]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) _
  have hcompNeg (y : ℝ) (hy : y ∈ Ioi 0) :
      1 - Real.exp (-negativeUnitExponent V y) ≤ tiltPrimitive κ (-1) y := by
    have h := (poissonExponent_tilt_envelope κ hsupp y (show 0 < y from hy).le).2
    simp only [tiltPrimitive, neg_one_mul, negativeUnitExponent]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) _
  have hpos := poisson_weighted_derivative_mono hweight hKpos.hasDeriv hUpos.hasDeriv
    hKpos.intWeightDerivative hKpos.intDerivativeWeight hUpos.intWeightDerivative
    hUpos.intDerivativeWeight hKpos.zeroLimit hUpos.zeroLimit hKpos.infinityLimit
    hUpos.infinityLimit hweightNeg hcompPos
  have hneg := poisson_weighted_derivative_mono hweight hUneg.hasDeriv hKneg.hasDeriv
    hUneg.intWeightDerivative hUneg.intDerivativeWeight hKneg.intWeightDerivative
    hKneg.intDerivativeWeight hUneg.zeroLimit hKneg.zeroLimit hUneg.infinityLimit
    hKneg.infinityLimit hweightNeg hcompNeg
  have hreferencePos :
      (∫ y in Ioi (0 : ℝ), tiltWeight 1 d y * positiveUnitTiltDeriv V y) =
        ∫ z in Ioi (0 : ℝ), (1 + z / V) ^ (V - d) * Real.exp (-z) := by
    simpa [tiltWeight] using poisson_unit_tilt_upper V d hV
  have hreferenceNeg :
      (∫ y in Ioi (0 : ℝ), tiltWeight (-1) d y * negativeUnitTiltDeriv V y) =
        ∫ z in Ioo (0 : ℝ) V, (1 - z / V) ^ (V - d) * Real.exp z := by
    rw [← poisson_unit_tilt_lower V d hV]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [negativeTiltWeight_complement d y hy]
    rw [tiltWeight, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]
  rw [hreferencePos] at hpos
  rw [hreferenceNeg] at hneg
  obtain ⟨hVd, hpd, hlast⟩ := poisson_gamma_extremizer V d p L hd hdV hd₂ hL hp hp₁
    (hmassPos.trans hpos.1) (hneg.1.trans hmassNeg)
  have hmass : κ univ = ENNReal.ofReal d := by
    rw [← hVd]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  refine ⟨hpd, ?_⟩
  rw [← hmass]
  by_contra hne
  have hlt := hneg.2 (fun y hy => by
    have h := (poissonExponent_tilt_envelope_strict κ hsupp hne y hy).2
    simp only [tiltPrimitive, neg_one_mul, negativeUnitExponent]
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) _)
  exact (hlt.trans_le hmassNeg).ne hlast

end Diffuse
