module

public import Joined.Window.Statements
public import FixedProof.LargeR.Unique
public import StarProof.LargeK.Statement

@[expose] public section

open Finset
open scoped BigOperators

namespace Window

def FranklConclusion (r t k n : ℕ) : Prop :=
  (∃ F : Family n, FranklLarge.Admissible r t k F ∧ F.card = FranklLarge.best r t k n) ∧
  ∀ F : Family n, FranklLarge.Admissible r t k F →
    F.card ≤ FranklLarge.best r t k n ∧
      (F.card = FranklLarge.best r t k n ↔ FranklLarge.IsBestFrankl r t k F)

def Stmt_StarProduct : Prop :=
  ∀ {n k t r : ℕ}, 1 ≤ t → 100 * t ≤ r → t ≤ k → r * k ≤ (r - 1) * n →
    ∀ F : Fin r → Family n, UniformCross.Uniform k F → UniformCross.CrossIntersecting t F →
      ∏ i, (F i).card ≤ (n - t).choose (k - t) ^ r ∧
      (∏ i, (F i).card = (n - t).choose (k - t) ^ r ↔
        ∃ T : Row n, T.card = t ∧ ∀ i, F i = UniformCross.fullStar k T)

def Stmt_ConjectureOfShifted : Prop :=
  ∀ {r t k n : ℕ}, 3 ≤ r → 1 ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
    (n + t + r - 3 < 2 * k → ∀ G : Family n, FranklLarge.Admissible r t k G →
      FranklLarge.Shifted G → FranklLarge.best r t k n ≤ G.card →
      FranklLarge.IsFrankl r t k G) → FranklConclusion r t k n

def Stmt_TheoremA : Prop :=
  ∀ σ : ℝ, σ ∈ Set.Ioo 0 1 →
    ∃ C : ℝ, ∀ {r t k n : ℕ}, C ≤ (r : ℝ) → r ≤ 100 * t → t ≤ k →
      r * k ≤ (r - 1) * n →
      ((n - t : ℕ) : ℝ) ≤ (1 - σ) * r * (n - k : ℕ) → FranklConclusion r t k n

noncomputable def fixedRScale (r t k n : ℕ) : ℝ :=
  (t : ℝ) * ((r : ℝ) * (n - k : ℕ) - n + t + t)

def Stmt_Corner : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧
    ∀ {t k n : ℕ}, C ≤ (t : ℝ) → t ≤ k → r * k ≤ (r - 1) * n →
      C * n * Real.log t ≤ fixedRScale r t k n → FranklConclusion r t k n

def Stmt_Cube50 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ C : ℝ, 0 < C → ∃ T : ℕ,
    ∀ {t k n : ℕ}, T ≤ t → 1 ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
      fixedRScale r t k n < C * n * Real.log t → FranklConclusion r t k n

def Stmt_ConditionalConsequence : Prop :=
  {rt : ℕ × ℕ | 3 ≤ rt.1 ∧ 1 ≤ rt.2 ∧
    ¬ ∀ n k : ℕ, rt.2 ≤ k → rt.1 * k ≤ (rt.1 - 1) * n →
      FranklConclusion rt.1 rt.2 k n}.Finite

end Window
