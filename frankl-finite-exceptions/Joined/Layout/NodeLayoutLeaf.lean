module

public import Joined.NodeAssemblyExists

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

abbrev RowVertex := Finset ℕ × ℕ

def NodeLinks (q : ℕ) (i a b : RowVertex) : Prop :=
  Disjoint a.1 b.1 ∧ a.1 ∪ b.1 = i.1 ∧ NodeFork q a.1.card b.1.card a.2 b.2 i.2

def NodeNested (U : Finset RowVertex) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬ Disjoint i.1 j.1 → i.1.card ≤ j.1.card →
    5*i.1.card ≤ 4*j.1.card

/-- Every leaf contains all rows of the root between two of its rows. -/
def NodeIntervals (B : Finset ℕ) (V : Finset RowVertex) : Prop :=
  ∀ i ∈ V, ∀ x ∈ i.1, ∀ y ∈ i.1, ∀ z ∈ B, x ≤ z → z ≤ y → z ∈ i.1

def NodeLayout (q t : ℕ) (root : RowVertex) (U V : Finset RowVertex)
    (l r : RowVertex → RowVertex) : Prop :=
  (∀ i ∈ U, 0 < i.1.card ∧ i.1 ⊆ root.1) ∧
  (∀ i ∈ V, (i.1.card = 2 ∨ i.1.card = 3) ∧ i.1 ⊆ root.1) ∧
  V.card ≤ root.1.card ∧ (V.filter (fun i => i.1.card = 3)).card = t ∧
  NodeNested U ∧ (∀ i ∈ U, NodeLinks q i (l i) (r i)) ∧
  (∀ f : RowVertex → ℝ, (∑ i ∈ U, (f (l i) + f (r i))) + f root =
    (∑ i ∈ U, f i) + ∑ i ∈ V, f i) ∧ NodeIntervals root.1 V

theorem node_layout_leaf (q : ℕ) (B : Finset ℕ) (h : B.card = 2 ∨ B.card = 3) :
    NodeLayout q (B.card%2) (B,1) ∅ {(B,1)} id id := by
  rcases h with h|h <;> simp +contextual [NodeLayout,NodeIntervals,NodeNested,filter_singleton,h]

end Window.Pairs
