module

public import Joined.RecursiveCoupling
public import Joined.Window.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

def OneSplitCoupling : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ (l h : ℕ) (a z : ℝ) (y : ℕ),
      2 ≤ l → h ≤ l → 0 < a → a ≤ 1 / 4 → splitQuantile l h (l / 2) y z →
      |(y : ℝ) - (h : ℝ) * (l / 2 : ℕ) / l -
        Real.sqrt (a * (1 - a) * (l / 2 : ℕ) * (l - l / 2 : ℕ) / l) * z| ≤
        C * (1 + z ^ 2 + (Real.sqrt h - Real.sqrt (l * a)) ^ 2)

def RecursiveCoupling : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ (r k M : ℕ), 8 ≤ r → 1 ≤ k → k ≤ M →
      1 / (2 * (r : ℝ)) ≤ (k : ℝ) / M → (k : ℝ) / M ≤ 2 / (r : ℝ) →
      ∃ μ : Measure ((Finset (Fin M)) × Vec M),
        IsUniformSlice (k := k) (μ.map Prod.fst) ∧ μ.map Prod.snd = stdGaussian (Vec M) ∧
        ∀ x : ℝ, 1 ≤ x →
          μ {a | ∃ j ≤ M, C * (x + Real.log (2 + (edgeDist M j : ℝ) / r)) <
              |bridgeError ((k : ℝ) / M) a.1 a.2 j|} ≤
            ENNReal.ofReal (C * Real.exp (-x))

theorem checked_one_split : OneSplitCoupling := split_coupling

theorem checked_recursive_coupling : RecursiveCoupling := recursive_coupling

theorem countPrefix_eq_window {n : ℕ} (X : Window.Row n) (j : ℕ) :
    countPrefix X j = Window.prefixCount j X := by
  unfold countPrefix Window.prefixCount
  congr 1
  ext x
  simp [Window.initialSegment]

end Diffuse
