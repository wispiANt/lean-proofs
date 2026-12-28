module

public import BoundProof.Bounded45.Inputs
public import FixedProof.LargeR.Unique

@[expose] public section

/-! Definitions for sequences of uniform families. -/

namespace Bounded45

open FranklLarge
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

/-- A sequence of uniform families in the variables of Proposition 6.1. -/
structure FamilySequence where
  r : ℕ → ℕ
  n : ℕ → ℕ
  k : ℕ → ℕ
  t : ℕ → ℕ
  F : (i : ℕ) → Finset (Finset (Fin (n i)))

def FamilySequence.d (s : FamilySequence) (i : ℕ) : ℕ := s.n i - s.k i

noncomputable def FamilySequence.ratio (s : FamilySequence) (i : ℕ) : ℝ :=
  (s.r i : ℝ) * s.d i / ((s.n i : ℝ) - s.t i)

noncomputable def FamilySequence.lambdaRatio (s : FamilySequence) (i : ℕ) : ℝ :=
  (s.t i : ℝ) / s.r i

/-- The pointwise hypotheses of Proposition 6.1, after converting complements
back to k-sets. The family is compared to every feasible initial-block model. -/
def FamilySequence.Eligible (s : FamilySequence) (θ T₁ : ℝ) (i : ℕ) : Prop :=
  s.r i ≤ 100 * s.t i ∧ s.n i ≤ s.r i * s.d i ∧ s.k i ≤ s.n i ∧
    s.n i + s.t i + s.r i - 3 < 2 * s.k i ∧
    1 + θ ≤ s.ratio i ∧ s.ratio i ≤ T₁ ∧
    Admissible (s.r i) (s.t i) (s.k i) (s.F i) ∧ Shifted (s.F i) ∧
    ∀ K : ℕ, s.t i + s.r i * K ≤ s.n i →
      (frankl (s.k i) K (initial (s.n i) (s.t i + s.r i * K))).card ≤ (s.F i).card

def FamilySequence.InitialModel (s : FamilySequence) (i : ℕ) : Prop :=
  ∃ K : ℕ, s.t i + s.r i * K ≤ s.n i ∧
    s.F i = frankl (s.k i) K (initial (s.n i) (s.t i + s.r i * K))

end Bounded45
