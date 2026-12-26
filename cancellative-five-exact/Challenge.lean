module

public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace CancellativeFive

def Valid {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  (∀ E ∈ H, E.card = 5) ∧
  ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, A ∪ B = A ∪ C → B = C

noncomputable def ex₅ (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (Valid (n := n))).sup Finset.card

def P (n : ℕ) : ℕ := ∏ j ∈ Finset.range 5, ((n + j) / 5)

/-- The canonical five parts, including empty parts for small orders. -/
abbrev Parts (n : ℕ) (i : Fin 5) := Fin ((n + i.val) / 5)

/-- All transversals, transported by a single relabelling of the vertices. -/
def BalancedFamily {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  ∃ g : (Σ i : Fin 5, Parts n i) ≃ Fin n,
    H = Finset.univ.image (fun f : (i : Fin 5) → Parts n i =>
      Finset.univ.image (fun i => g ⟨i, f i⟩))

def ExactFive : Prop :=
  ∀ n : ℕ, ex₅ n = P n ∧
    ∀ H : Finset (Finset (Fin n)), Valid H →
      H.card ≤ P n ∧ (H.card = P n ↔ BalancedFamily H)

theorem exact_five : ExactFive := by sorry

end CancellativeFive
