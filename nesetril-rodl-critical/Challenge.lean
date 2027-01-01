module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

open SimpleGraph Function Finset
namespace NR

variable {V : Type} {n : ℕ}

/-- Criticality tests every proper subgraph, including single-edge deletions. -/
def Critical (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.Colorable k ∧ ¬ G.Colorable (k - 1) ∧
    ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.Colorable (k - 1)

def FourConnected (G : SimpleGraph V) : Prop :=
  5 ≤ Nat.card V ∧ ∀ S : Finset V, S.card ≤ 3 →
    (G.induce (↑S : Set V)ᶜ).Connected

def Target : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ M : ℕ, ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V)
    (G : SimpleGraph V), N ≤ Nat.card V ∧ FourConnected G ∧ Critical G k ∧
      ∀ H : G.Subgraph, Critical H.coe (k - 1) → Nat.card H.verts ≤ M

theorem nesetril_rodl : Target := by sorry
