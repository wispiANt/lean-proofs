module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.MinimalCounterexample
public import Papers.arxiv_2606_16921.BipartiteMatching
public import West.Weight

/-! # Expensive components in a partial shadow

Adapted from Google DeepMind's MinimalCounterexample.lean (Apache License, Version 2.0).
The threshold here uses the weighted penalty.
-/

@[expose] public section

namespace Papers.arxiv_2606_16921

open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

def westIsHighComp {V : Type*} [Finite V] (H : Hypergraph V) (f : Set V → ℝ)
    (K : Finset V) : Prop :=
  1 ≤ penalty (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f)

noncomputable def westHighComps {V : Type*} [Fintype V] (H : Hypergraph V) (f : Set V → ℝ)
    (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact (G.gallaiEdmondsComps Finset.univ).filter (westIsHighComp H f)

noncomputable def westHighCompSubtypes {V : Type*} [Fintype V] (H : Hypergraph V)
    (f : Set V → ℝ) (G : SimpleGraph V) :
    Finset {K // K ∈ G.gallaiEdmondsComps Finset.univ} := by
  classical exact Finset.univ.filter fun K ↦ K.1 ∈ westHighComps H f G

noncomputable def westCompNeighborsA {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Finset V)) : Finset V := by
  classical
  exact (G.gallaiEdmondsA Finset.univ).filter fun u ↦ ∃ K ∈ S, ∃ v ∈ K, G.Adj v u


end Papers.arxiv_2606_16921
