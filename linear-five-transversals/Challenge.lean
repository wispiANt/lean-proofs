module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Lattice.Nat

@[expose] public section
namespace HenningYeo

variable {α : Type*} [DecidableEq α]

/-- Explicit vertices include isolates. Finsets rule out repeated edges. -/
def Five (V : Finset α) (E : Finset (Finset α)) : Prop :=
  ∀ e ∈ E, e ⊆ V ∧ e.card = 5

def Linear (E : Finset (Finset α)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

def Hits (E : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ e ∈ E, ∃ v ∈ T, v ∈ e

/-- Under Five, V itself witnesses existence. -/
noncomputable def tau (V : Finset α) (E : Finset (Finset α)) : ℕ :=
  sInf {k | ∃ T ⊆ V, Hits E T ∧ T.card = k}

variable (V : Finset α) (E : Finset (Finset α))

theorem linear_bound (h : Five V E) (l : Linear E) (hm : 1 ≤ E.card) :
    3520 * tau V E < 580 * V.card + 735 * E.card := by sorry

theorem linear_strict (h : Five V E) (l : Linear E) (hm : 1 ≤ E.card) :
    44 * tau V E < 9 * V.card + 7 * E.card := by sorry

theorem linear_weak (h : Five V E) (l : Linear E) :
    44 * tau V E ≤ 9 * V.card + 7 * E.card := by sorry

end HenningYeo
