module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! Sharp lower tails for bounded iid sums and Poisson sums. The two-point reduction follows Ling §2. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Chord

def binCDF (d k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (d.choose j : ℝ) * p^j * (1-p)^(d-j)

def candidate (d : ℕ) (c l : ℝ) (k : ℕ) : ℝ :=
  binCDF d k (c * (k + l) / d)

/-- Zero when the feasible index set is empty. -/
def V (d : ℕ) (c l : ℝ) : ℝ :=
  sSup (insert 0 (candidate d c l '' {k : ℕ | c * (k + l) ≤ d}))

def poisCDF (k : ℕ) (z : ℝ) : ℝ :=
  Real.exp (-z) * ∑ j ∈ Finset.range (k+1), z^j / j.factorial

def Vinf (c l : ℝ) : ℝ := ⨆ k : ℕ, poisCDF k (c * (k + l))

example : (Finset.range (0+1) : Finset ℕ) = {0} := by decide
example : (Nat.choose 6 2, Nat.factorial 3) = (15, 6) := by decide

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The law of the sum of points of intensity cν, specified by its Laplace
transform. This also covers infinite mass near zero. -/
def PoissonSum (c : ℝ) (ν : Measure ℝ) (S : Ω → ℝ) : Prop :=
  Measurable S ∧ (∀ᵐ ω ∂P, 0 ≤ S ω) ∧
  ∀ t : ℝ, 0 ≤ t →
    (∫ ω, Real.exp (-t * S ω) ∂P) =
      Real.exp (c * ∫ w, Real.exp (-t * w) - 1 ∂ν)

end Chord
