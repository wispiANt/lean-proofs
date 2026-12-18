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

theorem mixed_young (d : ℕ) (hd : 0 < d) (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Bound d p q 1 ↔ Region p q := by
  sorry

end YoungCube
