module

public import Mathlib

@[expose] public section

namespace SarvateZhang

/-- Blocks have no repeated points, but the same block may occur more than once. -/
abbrev Blocks (V : Type*) := Multiset (Finset V)

def IsTripleSystem {V : Type*} (B : Blocks V) : Prop :=
  B.filter (fun b => b.card ≠ 3) = 0

def pairMultiplicity {V : Type*} [DecidableEq V] (B : Blocks V) (x y : V) : ℕ :=
  (B.filter (fun b => x ∈ b ∧ y ∈ b)).card

/-- The first coordinate names the group; the second names a point within it. -/
def IsGDD (m n lam : ℕ) (B : Blocks (Fin m × Fin n)) : Prop :=
  IsTripleSystem B ∧
    ∀ x y : Fin m × Fin n, x ≠ y →
      pairMultiplicity B x y = if x.1 = y.1 then 0 else lam

def IsBIBD (v lam : ℕ) (B : Blocks (Fin v)) : Prop :=
  IsTripleSystem B ∧
    ∀ x y : Fin v, x ≠ y → pairMultiplicity B x y = lam

/-- An injection sends the source blocks into the target with multiplicity. -/
def Embeds {V W : Type*} (B : Blocks V) (C : Blocks W) : Prop :=
  ∃ f : V ↪ W, B.map (Finset.map f) ≤ C

def Works (m n lam s : ℕ) : Prop :=
  ∀ B : Blocks (Fin m × Fin n), IsGDD m n lam B →
    ∃ C : Blocks (Fin (m * n + s)), IsBIBD (m * n + s) lam C ∧ Embeds B C

/-- Saying that s is optimal includes both attainment and minimality. -/
def IsMinimum (m n lam s : ℕ) : Prop :=
  IsLeast {t : ℕ | Works m n lam t} s

def OpenClass (m n lam : ℕ) : Prop :=
  3 ≤ m ∧ (m % 6 = 1 ∨ m % 6 = 3) ∧ n % 6 = 5 ∧ (lam % 6 = 1 ∨ lam % 6 = 5)

def TwoPointCondition (m lam : ℕ) : Prop :=
  m % 6 = 1 ∧ m * (lam % 6) ≤ lam

def twoPointDecidable (m lam : ℕ) : Decidable (TwoPointCondition m lam) := by
  unfold TwoPointCondition
  infer_instance

end SarvateZhang
