module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace Window.Pairs

noncomputable section

/-- The baseline survival indicator at rank zero. -/
def baseline (i : ℤ) : ℝ := if i ≤ 0 then 1 else 0

/-- The signed difference of the survival indicators at ranks (T) and zero. -/
def cutoffDifference (T i : ℤ) : ℝ :=
  (if i ≤ T then 1 else 0) - baseline i

/-- The finite support interval of the signed cutoff difference. -/
def cutoffSupport (T : ℤ) : Finset ℤ := Ioc (min T 0) (max T 0)

/-- The rank-zero centered survival function of the second row. -/
def centeredSurvival (g : ℤ → Bool) (j : ℤ) : ℝ :=
  (if g j then 1 else 0) - baseline j

/-- The increment written as the centered survival difference and two corrections. -/
def trialIncrement (d : ℤ → ℤ → ℝ) (g : ℤ → Bool) (z i : ℤ) : ℝ :=
  d z i * centeredSurvival g (z - i) - d z (i - 1) * centeredSurvival g (z - i + 1)
    + (if z = i then 1 else 0) * d z i
    + (baseline (z - i + 1) - baseline z) * (d z i - d z (i - 1))

def contrastVariance (a : ℝ) (v : ℝ≥0) : ℝ := 2 * (1 + a) * (v : ℝ)

def pairDenominator (a d : ℝ) (v : ℝ≥0) : ℝ :=
  (1 + a) ^ 2 - d * (1 - a ^ 2) * (v : ℝ)

def contrastWeight (a d : ℝ) (v : ℝ≥0) (t : ℝ) : ℝ :=
  let B := pairDenominator a d v
  Real.sqrt (1 + d * contrastVariance a v / B) * Real.exp (-(d * t ^ 2) / (2 * B))

/-- The strength for the isotropic weight on the two-dimensional contrast plane. -/
def tripleStrength (a d : ℝ) (v : ℝ≥0) : ℝ :=
  3 * d / (2 * (1 + a) ^ 2 * (1 + d * (v : ℝ)) - 3 * d * (1 + a) * (v : ℝ))

def normalizedTilt (q : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  Real.sqrt (1 + q * (v : ℝ)) * Real.exp (-(q * x ^ 2) / 2)

def tiltedVariance (q : ℝ) (v : ℝ≥0) : ℝ≥0 :=
  ((v : ℝ) / (1 + q * (v : ℝ))).toNNReal

def commonVariance (a : ℝ) (v : ℝ≥0) : ℝ≥0 :=
  ((1 - 2 * a) * (v : ℝ) / 3).toNNReal

def firstContrastVariance (a : ℝ) (v : ℝ≥0) : ℝ≥0 :=
  ((1 + a) * (v : ℝ) / 2).toNNReal

def secondContrastVariance (a : ℝ) (v : ℝ≥0) : ℝ≥0 :=
  ((1 + a) * (v : ℝ) / 6).toNNReal

/-- §32.2. The derivative is in the second argument. Its iterated Fréchet
derivatives bound all mixed derivatives in the two real variables. The decay
constant and derivative bound are fixed for the whole sequence of weights. -/
def AllowedWeight (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (C c : ℝ) : Prop :=
  0 < c ∧
  (∀ t : ℝ, F t 0 = 0 ∧ Differentiable ℝ (F t)) ∧
  (∀ t w : ℝ, 0 ≤ deriv (F t) w) ∧
  (∀ w : ℝ, ∫ t, F t w ∂gaussianReal 0 v = w) ∧
  let G : ℝ × ℝ → ℝ := fun tw => deriv (F tw.1) tw.2
  ContDiff ℝ 8 G ∧
  (∀ n : ℕ, n ≤ 8 → ∀ t w : ℝ, ‖iteratedFDeriv ℝ n G (t, w)‖ ≤ C * Real.exp (-(c * t ^ 2))) ∧
  (∀ t w₁ w₂ : ℝ, 2 ≤ |w₁| → 2 ≤ |w₂| → G (t, w₁) = G (t, w₂))

/-- The integral defining the primitive of the contrast correction in §32.3. -/
def contrastPrimitive (A η : ℝ → ℝ) (t w : ℝ) : ℝ :=
  ∫ s in 0..w, η s * (Real.exp (A t * s) - 1)

/-- Center the primitive by subtracting a bump of mean one, and rescale the
linear part by its prescribed mass. -/
def compensatedWeight (μ : Measure ℝ) (H l b A η : ℝ → ℝ) (κ : ℝ) (t w : ℝ) : ℝ :=
  let raw : ℝ → ℝ := fun x => l x * H x * contrastPrimitive A η x w
  let g : ℝ → ℝ := fun x => b x / (∫ y, b y ∂μ)
  (H t * w + (raw t - g t * ∫ x, raw x ∂μ)) / (1 - κ)

def labelAverage {α : Type*} (M : Finset α) (c : α → ℝ) : ℝ :=
  (∑ x ∈ M, c x) / M.card

/-- The conditional normalizer on one aggregate, before averaging aggregates. -/
def trialNormalizer {Ω : Type*} (S : Finset Ω) (D : Ω → ℝ) : ℝ :=
  (∑ s ∈ S, D s) / S.card

/-- The probability mass of a split order. Use the ordinary uniform order
when the conditional normalizer is strictly below one half. -/
def trialMass {Ω : Type*} (S : Finset Ω) (D : Ω → ℝ) (s : Ω) : ℝ :=
  if 1 ≤ trialNormalizer S D + trialNormalizer S D then D s / (S.card * trialNormalizer S D)
  else (S.card : ℝ)⁻¹

end
end Window.Pairs
