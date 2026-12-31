module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
namespace AsymmetricCovering

abbrev Word (n : ℕ) := Finset (Fin n)

/-- A word is its set of one bits. For comparable words the Hamming distance
is the size of the difference. Complementing every word exchanges this
convention with Cooper's moves from a center by raising zeros to ones. -/
def Covers {n : ℕ} (R : ℕ) (C : Finset (Word n)) : Prop :=
  ∀ x : Word n, ∃ c ∈ C, x ⊆ c ∧ (c \ x).card ≤ R

noncomputable def D (n R : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Word n), Covers R C ∧ C.card = k}

def Target : Prop :=
  ∀ R : ℕ, 1 ≤ R → Filter.Tendsto
    (fun n : ℕ => (n : ℝ)^R * (D n R : ℝ) / (2 : ℝ)^n)
    Filter.atTop (nhds ((2 : ℝ)^R * (R.factorial : ℝ)))

theorem asymmetric_covering_limit :
  ∀ R : ℕ, 1 ≤ R → Filter.Tendsto
    (fun n : ℕ => (n : ℝ)^R * (D n R : ℝ) / (2 : ℝ)^n)
    Filter.atTop (nhds ((2 : ℝ)^R * (R.factorial : ℝ))) := by sorry

end AsymmetricCovering
