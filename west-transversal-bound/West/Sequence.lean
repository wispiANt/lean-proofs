module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

/- The admissibility condition below follows Google DeepMind's MinimalCounterexample.lean
(Apache License, Version 2.0), repackaged as a relation between successive graphs. -/

public import West.Ordered

public section

namespace Papers.arxiv_2606_16921

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

variable {V : Type*} [Fintype V]

/-- An admissible edge addition. Both the deficiency and the positive size of A are required. -/
@[expose] def Step (H : Hypergraph V) (x : V) (Gk Gk1 : SimpleGraph V) : Prop :=
  ((Gk.gallaiEdmondsA Finset.univ).card + 1 = (Gk.gallaiEdmondsComps Finset.univ).card ∧
    1 ≤ (Gk.gallaiEdmondsA Finset.univ).card) ∧
  ∃ u w : V,
    {u, w} ∈ E(H) ∧ ¬ Gk.Adj u w ∧
    Gk1 = Gk ⊔ SimpleGraph.fromEdgeSet {s(u, w)} ∧
    ∃ K ∈ Gk.gallaiEdmondsComps Finset.univ,
      3 ≤ K.card ∧ x ∉ K ∧ ((u ∈ K ∧ w ∉ K) ∨ (w ∈ K ∧ u ∉ K))

/-- Reachability by admissible additions from the initial shadow. -/
inductive Reach (H : Hypergraph V) (x : V) : SimpleGraph V → Prop where
  | initial : Reach H x (initialShadowGraph H x)
  | step {G G' : SimpleGraph V} : Reach H x G → Step H x G G' → Reach H x G'

variable {H : Hypergraph V} {x : V} {G : SimpleGraph V}

/-- Unroll a reachability proof as a sequence with a last index. -/
theorem Reach.exists_sequence (hr : Reach H x G) :
    ∃ (n : ℕ) (g : ℕ → SimpleGraph V), g 0 = initialShadowGraph H x ∧ g n = G ∧
      ∀ k < n, Step H x (g k) (g (k + 1)) := by
  induction hr with
  | initial => exact ⟨0, fun _ ↦ initialShadowGraph H x, rfl, rfl, by simp⟩
  | @step G G' _ hs ih =>
    obtain ⟨n, g, h0, hn, hg⟩ := ih
    refine ⟨n + 1, fun i ↦ if i ≤ n then g i else G', by simp [h0], by simp, ?_⟩
    intro k hk
    dsimp only
    rw [ite_eq_left (by omega : k ≤ n)]
    by_cases h : k < n
    · rw [ite_eq_left (by omega : k + 1 ≤ n)]
      exact hg k h
    · have heq : k = n := by omega
      subst k
      rw [ite_eq_right (by omega : ¬ n + 1 ≤ n), hn]
      exact hs

/-- Reaching a factor-critical graph suffices to save an edge. -/
theorem saving_of_reach (hcard : 1 < Nat.card V) (hr : Reach H x G)
    (hfc : G.IsFactorCritical) : edgeCoverNum H ≤ (Nat.card V - 1) / 2 := by
  obtain ⟨n, g, h0, hn, hg⟩ := hr.exists_sequence
  refine saving_of_sequence hcard x (n + 1) (fun i ↦ g i.val) (by omega) h0 ?_ ?_
  · change (g n).IsFactorCritical
    rwa [hn]
  · exact fun k hk ↦ hg k (by omega)

end Papers.arxiv_2606_16921
