module

public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Rank five of the conjecture on p. 24 of Bollobás (1974).
Only the density, multiples of five and eventual exactness are requested. -/
open Filter
namespace CancellativeFive

def Valid {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  (∀ E ∈ H, E.card = 5) ∧
  ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, A ∪ B = A ∪ C → B = C

noncomputable def ex₅ (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (Valid (n := n))).sup Finset.card

def P (n : ℕ) : ℕ := ∏ j ∈ Finset.range 5, ((n + j) / 5)

theorem sharp (n : ℕ) : 3125 * ex₅ n ≤ n ^ 5 := by sorry

theorem multiples (n : ℕ) (h : 5 ∣ n) : ex₅ n = P n := by sorry

theorem eventual : ∃ N : ℕ, ∀ n ≥ N, ex₅ n = P n := by sorry

theorem density : Tendsto (fun n : ℕ => (ex₅ n : ℝ) / (n.choose 5 : ℝ))
    atTop (nhds (120 / 3125 : ℝ)) := by sorry

end CancellativeFive
