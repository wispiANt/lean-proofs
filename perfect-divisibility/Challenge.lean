module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/- Hoàng, arXiv:2506.12660v2, Conjecture 4.1 and arXiv:1510.02324v3, Problem 8.2. -/
open SimpleGraph

namespace Hoang

variable {V : Type} (G : SimpleGraph V)

def OddHoleFree : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → IsEmpty (cycleGraph n ↪g G)

def HasEdge : Prop := ∃ x y, G.Adj x y

def IsPerfect : Prop :=
  ∀ S : Set V, (G.induce S).chromaticNumber = (G.induce S).cliqueNum

def PerfectlyDivisible : Prop :=
  ∀ S : Set V, HasEdge (G.induce S) →
    ∃ P : Set V, P ⊆ S ∧ IsPerfect (G.induce P) ∧
      (G.induce (S \ P)).cliqueNum < (G.induce S).cliqueNum

def StrongTarget : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    OddHoleFree H ∧ HasEdge H ∧
      ¬ ∃ P : Set W, IsPerfect (H.induce P) ∧
        (H.induce (Set.univ \ P)).cliqueNum < H.cliqueNum

def Target : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    OddHoleFree H ∧ ¬ PerfectlyDivisible H

end Hoang

namespace Hoang

theorem strong : StrongTarget := by sorry

theorem counterexample : Target := by sorry

end Hoang
