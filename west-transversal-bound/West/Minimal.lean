module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

/- Adapted from Google DeepMind’s MinimalCounterexample.lean under Apache 2.0.
The threshold uses the weighted penalty for West’s conjecture. -/
public import West.Weight
public import Papers.arxiv_2606_16921.MinimalCounterexample

@[expose] public section

namespace Papers.arxiv_2606_16921

open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def even_matchedOn unmatchedOn unmatchedOn_def
  matchedOn_add_unmatchedOn)

universe u

section Definitions

/-- Predicate asserting that a finite spanning edge-covering hypergraph `H` of maximum rank at
most `3` is a counterexample to the weighted local bound: `shadowGraph H` is factor-critical and `H`
admits an exact fractional edge cover `f` with `penalty H f < 1`, yet
`¬ (edgeCoverNum H ≤ (Nat.card V - 1) / 2)`. -/
def IsWestCounterexample {V : Type*} [Finite V] (H : Hypergraph V) : Prop :=
  IsSpanning H ∧ IsEdgeCovering H ∧ HasMaxRankLe H 3 ∧
    (shadowGraph H).IsFactorCritical ∧
    (∃ f : Set V → ℝ, IsExactFracEdgeCover H f ∧ penalty H f < 1) ∧
    ¬ (edgeCoverNum H ≤ (Nat.card V - 1) / 2)

lemma isWestCounterexample_def {V : Type*} [Finite V] (H : Hypergraph V) :
    IsWestCounterexample H ↔
      IsSpanning H ∧ IsEdgeCovering H ∧ HasMaxRankLe H 3 ∧
        (shadowGraph H).IsFactorCritical ∧
        (∃ f : Set V → ℝ, IsExactFracEdgeCover H f ∧ penalty H f < 1) ∧
        ¬ (edgeCoverNum H ≤ (Nat.card V - 1) / 2) := Iff.rfl

@[simp, grind =]
theorem isWestCounterexample_iff {V : Type*} [Finite V] (H : Hypergraph V) :
    IsWestCounterexample H ↔
      IsSpanning H ∧ IsEdgeCovering H ∧ HasMaxRankLe H 3 ∧
        (shadowGraph H).IsFactorCritical ∧
        (∃ f : Set V → ℝ, IsExactFracEdgeCover H f ∧ penalty H f < 1) ∧
        ¬ (edgeCoverNum H ≤ (Nat.card V - 1) / 2) := Iff.rfl

/-- Any counterexample to the weighted local bound has a nonempty vertex set. -/
theorem IsWestCounterexample.nonempty {V : Type*} [Finite V] {H : Hypergraph V}
    (hce : IsWestCounterexample H) : Nonempty V := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hcov0 : IsEdgeCover H ((∅ : Finset (Set V)) : Set (Set V)) :=
    ⟨by simp, fun v _ ↦ (hemp.false v).elim⟩
  have hle : edgeCoverNum H ≤ (Nat.card V - 1) / 2 :=
    (edgeCoverNum_le_of_isEdgeCover hcov0).trans (Nat.zero_le _)
  exact hce.2.2.2.2.2 hle

/-- Any counterexample to the weighted local bound has an odd number of vertices. -/
theorem IsWestCounterexample.odd_natCard {V : Type*} [Finite V] {H : Hypergraph V}
    (hce : IsWestCounterexample H) : Odd (Nat.card V) := by
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hce.nonempty
  rw [Nat.card_eq_fintype_card]
  exact IsFactorCritical.odd_card hce.2.2.2.1

/-- A minimum-order counterexample to the weighted local bound. -/
def IsMinimalWestCounterexample {V : Type u} [Finite V] (H : Hypergraph V) : Prop :=
  IsWestCounterexample H ∧
    ∀ {W : Type u} [Finite W] (H' : Hypergraph W),
      IsWestCounterexample H' → Nat.card V ≤ Nat.card W

end Definitions

theorem IsWestCounterexample.one_lt {V : Type*} [Finite V] {H : Hypergraph V}
    (hce : IsWestCounterexample H) : 1 < Nat.card V := by
  classical
  let := Fintype.ofFinite V
  by_contra! hc
  rw [Nat.card_eq_fintype_card] at hc
  have := Fintype.card_le_one_iff_subsingleton.mp hc
  obtain ⟨v⟩ := hce.nonempty
  obtain ⟨f, hf, hp⟩ := hce.2.2.2.2.1
  apply hp.not_ge
  rw [← hf.2 v (hce.1 ▸ Set.mem_univ v), vertexCoverWeight_def, Finset.sum_filter]
  refine Finset.sum_le_sum fun e he ↦ ?_
  split_ifs with hv
  · have heq : e = {v} := by
      ext w
      exact ⟨fun _ ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim _ _),
        fun hw ↦ (Set.mem_singleton_iff.mp hw).symm ▸ hv⟩
    simp [heq, cost]
  · exact mul_nonneg (cost_nonneg _) (hf.1 e (mem_edgeFinset.mp he))

end Papers.arxiv_2606_16921
