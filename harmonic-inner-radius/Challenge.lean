module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Basic


@[expose] public section

open Complex Metric Filter Set Topology InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace Harmonic
/-- Analytic dilatation of the harmonic pair. -/
def dil (h g : ℂ → ℂ) (z : ℂ) := deriv g z / deriv h z

/-- The associated harmonic map. -/
def mapping (h g : ℂ → ℂ) (z : ℂ) := h z + conj (g z)

/-- Sense-preserving harmonic pairs on the disk, normalized at zero. -/
structure DiskMap (h g : ℂ → ℂ) : Prop where
  hh : AnalyticOnNhd ℂ h (ball 0 1)
  hg : AnalyticOnNhd ℂ g (ball 0 1)
  hd : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0
  hw : ∀ z ∈ ball (0 : ℂ) 1, ‖dil h g z‖ < 1
  h0 : h 0 = 0
  g0 : g 0 = 0
  h1 : deriv h 0 = 1

/-- Modulus of the hyperbolic derivative of the dilatation. -/
def speed (h g : ℂ → ℂ) (z : ℂ) :=
  (1-‖z‖^2)*‖deriv (dil h g) z‖ / (1-‖dil h g z‖^2)

namespace Disk

/- Adapted from Google DeepMind's PaperLib (Apache-2.0), with
   real-derivative formulas and the explicit unit disk density. -/
def dz (f : ℂ → ℂ) (z : ℂ) :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

def dbar (f : ℂ → ℂ) (z : ℂ) :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

def jac (f : ℂ → ℂ) (z : ℂ) :=
  ‖dz f z‖ ^ 2 - ‖dbar f z‖ ^ 2

def pre (f : ℂ → ℂ) (z : ℂ) :=
  dz (fun w => (jac f w : ℂ)) z / jac f z

def schwarzian (f : ℂ → ℂ) (z : ℂ) :=
  dz (pre f) z - pre f z ^ 2 / 2

def schwarzianNorm (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal (‖schwarzian f z‖ / ((1 - ‖z‖ ^ 2)⁻¹) ^ 2)

def radius : ℝ≥0∞ :=
  ⨆ (c : ℝ≥0) (_ : ∀ f : ℂ → ℂ, HarmonicOnNhd f (ball 0 1) →
    (∀ z ∈ ball (0 : ℂ) 1, ∃ U ∈ 𝓝 z, InjOn f U) →
    schwarzianNorm f ≤ (c : ℝ≥0∞) → InjOn f (ball 0 1)), (c : ℝ≥0∞)

/-- Values obtained as the normalized pair and the disk point both vary. -/
def speeds (L : ℝ) : Set ℝ :=
  {s | ∃ h g : ℂ → ℂ, DiskMap h g ∧
    schwarzianNorm (mapping h g) ≤ ENNReal.ofReal L ∧
    ∃ z ∈ ball (0 : ℂ) 1, speed h g z = s}

/-- Supremal hyperbolic dilatation norm at Schwarzian bound L. -/
def R (L : ℝ) := sSup (speeds L)

end Disk

/-- An explicit lower bound for the harmonic inner radius of the unit disk. -/
theorem one_thousandth_le_harmonicInnerRadius :
    (1 / 1000 : ℝ≥0∞) ≤ Disk.radius := by
  sorry

/-- The leading asymptotic as the Schwarzian bound decreases to zero. -/
theorem sharp_asymptotic :
    Tendsto (fun L : ℝ => Disk.R L / (9*L/2)^(1/4 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  sorry

end Harmonic
