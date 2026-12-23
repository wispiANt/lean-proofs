module

public import Harmonic

@[expose] public section

open Complex Metric Filter Set Topology InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace Harmonic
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

theorem Disk.norm_eq (f : ℂ → ℂ) :
    Disk.schwarzianNorm f = harmonicSchwarzianNorm f (ball 0 1) := by
  have hd : Disk.dz = planarWirtingerDeriv := by
    funext u z
    exact (planarWirtingerDeriv_eq_fderiv u z).symm
  have hb : Disk.dbar = planarWirtingerDerivBar := by
    funext u z
    exact (planarWirtingerDerivBar_eq_fderiv u z).symm
  have hs : Disk.schwarzian = harmonicSchwarzian := by
    funext u z
    unfold Disk.schwarzian Disk.pre Disk.jac
    simp only [hd, hb, harmonicSchwarzian_def, harmonicPreSchwarzian_def, complexJacobian_def]
  unfold Disk.schwarzianNorm harmonicSchwarzianNorm
  refine iSup_congr fun z => iSup_congr fun hz => ?_
  rw [hs, hyperbolicDensity_ball_zero_one hz]

theorem Disk.radius_eq : Disk.radius = harmonicInnerRadius (ball (0 : ℂ) 1) := by
  simp only [Disk.radius, Disk.norm_eq, harmonicInnerRadius_def, isLocallyUnivalentOn_def,
    isLocallyUnivalentAt_def]

theorem Disk.R_eq : Disk.R = Harmonic.R := by
  funext L
  unfold Disk.R Disk.speeds
  simp only [Disk.norm_eq]
  rfl

/-- An explicit lower bound for the harmonic inner radius of the unit disk. -/
theorem one_thousandth_le_harmonicInnerRadius :
    (1 / 1000 : ℝ≥0∞) ≤ Disk.radius := by
  rw [Disk.radius_eq]
  exact radius_of_boundaryEstimate boundary_estimate

/-- The leading asymptotic as the Schwarzian bound decreases to zero. -/
theorem sharp_asymptotic :
    Tendsto (fun L : ℝ => Disk.R L / (9*L/2)^(1/4 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  rw [Disk.R_eq]
  exact asymptotic_of_circleCompactness circle_compactness

end Harmonic
