module

public import West.Weight

/-! # Data of the last configuration for pair substitution -/

@[expose] public section
namespace Papers.arxiv_2606_16921
open _root_.Papers.arxiv_2606_16921.Hypergraph

universe u
variable {V : Type u}

/-- Two vertices whose only incident triples have a common pair. -/
structure SyntheticPreConfig (H : Hypergraph V) (y z a b : V) : Prop where
  yz : y ≠ z
  ya : y ≠ a
  yb : y ≠ b
  za : z ≠ a
  zb : z ≠ b
  ab : a ≠ b
  hy : {y,a,b} ∈ H.edgeSet
  hz : {z,a,b} ∈ H.edgeSet
  triples : ∀ e ∈ H.edgeSet, e.ncard = 3 → (y ∈ e ∨ z ∈ e) → {a,b} ⊆ e

/-- Once the pair itself has positive mass, the synthetic cover lifts. -/
structure SyntheticConfig (H : Hypergraph V) (y z a b : V) : Prop
    extends SyntheticPreConfig H y z a b where
  pair : {y,z} ∈ H.edgeSet

variable [Finite V] (H : Hypergraph V) (f : Set V → ℝ) (y z a b : V)

open Classical in
noncomputable def synT : ℝ := ∑ e ∈ edgeFinset H,
  if e.ncard = 3 ∧ (y ∈ e ∨ z ∈ e) then f e else 0

open Classical in
noncomputable def synS : ℝ := ∑ e ∈ edgeFinset H,
  if e.ncard = 1 ∧ (y ∈ e ∨ z ∈ e) then f e else 0

open Classical in
noncomputable def synJ : ℝ := ∑ e ∈ edgeFinset H,
  if e.ncard = 2 ∧ (y ∈ e ∨ z ∈ e) ∧ e ≠ {y,z} ∧ ¬(a ∈ e ∨ b ∈ e) then f e else 0

open Classical in
noncomputable def synF : ℝ := ∑ e ∈ edgeFinset H,
  if e.ncard = 2 ∧ (y ∈ e ∨ z ∈ e) ∧ (a ∈ e ∨ b ∈ e) then f e else 0

end Papers.arxiv_2606_16921
