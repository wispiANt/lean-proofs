module

public import Joined.Window.Defs

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped BigOperators Topology

noncomputable section

/-- The tests and scores of §11, indexed along the sequence. -/
structure HomogeneousSequence where
  r : ℕ → ℕ
  d : ℕ → ℕ
  test : (i : ℕ) → Test (r i * d i)
  coeff : (i : ℕ) → Fin (r i * d i) → ℝ

namespace HomogeneousSequence

abbrev N (s : HomogeneousSequence) (i : ℕ) : ℕ := s.r i * s.d i

def εAdmissible (s : HomogeneousSequence) (ε : ℝ) (i : ℕ) : Prop :=
  ∀ rows : Fin (s.r i) → Row (s.N i),
    (∀ a, rows a ∈ slice (s.N i) (s.d i) ∧ 0 < s.test i (rows a)) →
    ε * s.r i ≤ ((Finset.univ \ Finset.univ.biUnion rows).card : ℝ)

def average (s : HomogeneousSequence) (i : ℕ) (f : Test (s.N i)) : ℝ :=
  expectation (slice (s.N i) (s.d i)) f

def V (s : HomogeneousSequence) (i : ℕ) : Test (s.N i) := score (s.coeff i)

def threshold (s : HomogeneousSequence) (i : ℕ) : Test (s.N i) :=
  fun X => if 0 ≤ s.V i X then 1 else 0

def tau (s : HomogeneousSequence) (i : ℕ) : ℝ := maxAbs (s.coeff i)

def mu (s : HomogeneousSequence) (i : ℕ) : ℝ :=
  s.average i (s.test i) - 1 / (1 + 1)

def discrepancy (s : HomogeneousSequence) (i : ℕ) : ℝ :=
  s.average i fun X => |s.test i X - s.threshold i X| * min 1 |s.V i X|

/-- In finite-dimensional L² the squared projection norm is the supremum
of squared correlations with linear statistics in its subspace's unit ball. -/
def projection (s : HomogeneousSequence) (i : ℕ) : ℝ :=
  sSup {a | ∃ w : Fin (s.N i) → ℝ,
    s.average i (score w) = 0 ∧
    s.average i (fun X => score w X * s.V i X) = 0 ∧
    s.average i (fun X => (score w X)^2) ≤ 1 ∧
    a = (s.average i (fun X => (s.test i X - s.threshold i X) * score w X))^2}

def cubic (s : HomogeneousSequence) (i : ℕ) : ℝ :=
  (∑ x, (s.coeff i x)^3) / s.r i

def pairCubic (s : HomogeneousSequence) (i : ℕ) : ℝ :=
  (∑ x, ∑ y with x < y, |s.coeff i x - s.coeff i y|^3) / ((s.r i : ℝ) * s.N i)

def xi (s : HomogeneousSequence) (i : ℕ) : ℝ :=
  s.tau i + s.discrepancy i + s.projection i + |s.mu i|

def budget (s : HomogeneousSequence) (i : ℕ) : ℝ := s.tau i + s.projection i

def deficit (s : HomogeneousSequence) (i : ℕ) : ℝ :=
  let two : ℝ := 1 + 1
  let six := two * (two + 1)
  max 0 (Real.sqrt (two * Real.pi) * s.mu i - s.pairCubic i / two + s.cubic i / six)

def tail (s : HomogeneousSequence) (b : ℝ) (i : ℕ) : ℝ :=
  s.average i fun X => if s.V i X < -b then s.test i X else 0

def Valid (s : HomogeneousSequence) (ε : ℝ) : Prop :=
  Tendsto s.r atTop atTop ∧ Tendsto s.d atTop atTop ∧
  (∀ᶠ i in atTop,
    ShiftedTest (d := s.d i) (s.test i) ∧ s.εAdmissible ε i ∧
      HomogeneousScores (s.N i) (s.d i) (s.coeff i)) ∧
  Tendsto s.tau atTop (𝓝 0) ∧
  Tendsto (fun i => s.average i (fun X => |s.test i X - s.threshold i X|)) atTop (𝓝 0)

end HomogeneousSequence

/-- §11, Theorem H, in the sequence form of §35. -/
def Stmt_H : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : HomogeneousSequence, s.Valid ε →
      (∀ᶠ i in atTop, s.mu i + c * s.discrepancy i ≤ C * s.budget i) ∧
      LittleO s.deficit s.xi ∧
      ∀ b : ℝ, 0 < b → LittleO (s.tail b) s.xi

/-- §11, Corollary H′, with the eventual lower bound expressed by a fixed constant. -/
def Stmt_H' : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ s : HomogeneousSequence, s.Valid ε →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, -(C * s.budget i) ≤ s.mu i) →
    BigO (fun i => |s.mu i| + s.discrepancy i) s.budget ∧
    BigO s.xi s.budget ∧ LittleO s.deficit s.budget ∧
    ∀ b : ℝ, 0 < b → LittleO (s.tail b) s.budget

end

end Window.Location
