module
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace YoungCube

def Bound (d : ℕ) (p q C : ℝ≥0∞) : Prop :=
  ∀ F G : (Fin d → ℤ) → ℝ,
    Function.support F ⊆ Set.range (fun x : Fin d → Fin 2 => fun i => ((x i).val : ℤ)) →
    Function.support G ⊆ Set.range (fun x : Fin d → Fin 2 => fun i => ((x i).val : ℤ)) →
    eLpNorm (fun z => ∑' y, F (z - y) * G y) 2 Measure.count ≤
      C * (eLpNorm F p Measure.count * eLpNorm G q Measure.count)

def Root (s t : ℝ) : Prop :=
  0 < t ∧ sinh (s / 2 * t) = 2 * sinh ((1 - s / 2) * t)

def T (s : ℝ) : ℝ := by
  classical
  exact if h : 1 < s ∧ s < 4 / 3 ∧ ∃ t, Root s t then h.2.2.choose else 0

def D (s t : ℝ) := (2 * cosh (s / 2 * t)) ^ (2 / s)

def B (s : ℝ) := (4 * cosh (T s) + 2) / D s (T s)

def Region (p q : ℝ≥0∞) : Prop :=
  p ≤ 2 ∧ q ≤ 2 ∧ (p = 1 ∨ q = 1 ∨
    (1 < p ∧ 1 < q ∧ B p.toReal ≤ (2 : ℝ) ^ (2 / q.toReal) ∧
      B q.toReal ≤ (2 : ℝ) ^ (2 / p.toReal)))

def pairSq (p : ℝ≥0∞) (a b : ℝ) : ℝ :=
  if p = ⊤ then (max a b)^2 else (a ^ p.toReal + b ^ p.toReal) ^ (2 / p.toReal)

def outSq (a b c e : ℝ) : ℝ := (a^2+b^2)*(c^2+e^2)+2*a*b*c*e

def Scalar (p q : ℝ≥0∞) (K : ℝ) : Prop :=
  ∀ a b c e : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e →
    outSq a b c e ≤ K * (pairSq p a b * pairSq q c e)

end YoungCube
