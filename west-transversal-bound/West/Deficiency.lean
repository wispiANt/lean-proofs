module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.GraphPrelims
public import West.Weight

/-! # Counting components with large trace penalty

Adapted from `highComps_deficiency_bound` in `RankThreeReduction.lean` of Google DeepMind's
formal-papers project (Apache License, Version 2.0).
The argument here uses an exact cover and allows edges of size below three.
-/

public section

namespace Papers.arxiv_2606_16921

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

/-- Components with trace penalty at least one can exceed their Gallai–Edmonds
neighborhood in number by at most the global penalty. -/
theorem west_deficiency_bound {V : Type*} [Fintype V]
    {H : Hypergraph V} (hrank : HasMaxRankLe H 3) (hspan : IsSpanning H)
    {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f) {S : Finset (Finset V)}
    (hS_sub : ∀ K ∈ S, K ∈ (shadowGraph H).gallaiEdmondsComps Finset.univ)
    (hS_high : ∀ K ∈ S,
      1 ≤ penalty (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f)) :
    (S.card : ℝ) ≤
      (((by classical exact ((shadowGraph H).gallaiEdmondsA Finset.univ).filter fun u ↦
        ∃ K ∈ S, ∃ v ∈ K, (shadowGraph H).Adj v u) : Finset V).card : ℝ) + penalty H f := by
  classical
  let G := shadowGraph H
  let A := G.gallaiEdmondsA Finset.univ
  let NA : Finset V := ((shadowGraph H).gallaiEdmondsA Finset.univ).filter fun u ↦
    ∃ K ∈ S, ∃ v ∈ K, (shadowGraph H).Adj v u
  obtain ⟨hCbasic, _, hCdisj, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  -- Every edge meets at most one component, even when it crosses its boundary.
  let hits : Finset V → Finset (Set V) := fun K ↦
    (edgeFinset H).filter fun e ↦ (e ∩ (K : Set V)).Nonempty
  have hhits_disj : (S : Set (Finset V)).PairwiseDisjoint hits := by
    intro K₁ hK₁ K₂ hK₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨heE, ⟨v₁, hv₁e, hv₁K₁⟩⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, ⟨v₂, hv₂e, hv₂K₂⟩⟩ := Finset.mem_filter.mp he₂
    have hv₁₂ : v₁ ≠ v₂ := fun heq ↦
      Finset.disjoint_left.mp (hCdisj (hS_sub K₁ hK₁) (hS_sub K₂ hK₂) hne) hv₁K₁ (heq ▸ hv₂K₂)
    have hadj : G.Adj v₁ v₂ := (shadowGraph_adj_iff_exists_mem hrank).mpr
      ⟨hv₁₂, e, mem_edgeFinset.mp heE, hv₁e, hv₂e⟩
    rcases gallaiEdmonds_adj_mem_comp_or_A (hS_sub K₁ hK₁) hv₁K₁ (Finset.mem_univ v₂) hadj with
      hv₂_in | hv₂A
    · exact Finset.disjoint_left.mp (hCdisj (hS_sub K₁ hK₁) (hS_sub K₂ hK₂) hne) hv₂_in hv₂K₂
    · exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
        ((hCbasic K₂ (hS_sub K₂ hK₂)).2.1 hv₂K₂) hv₂A
  let edgeCross : Finset V → Finset (Set V) := fun K ↦
    (hits K).filter fun e ↦ (e \ (K : Set V)).Nonempty
  have hcross_disj : (S : Set (Finset V)).PairwiseDisjoint edgeCross := by
    intro K₁ hK₁ K₂ hK₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (hhits_disj hK₁ hK₂ hne)
  have hcross_sub : S.biUnion edgeCross ⊆ (edgeFinset H).filter (fun e ↦ ∃ u ∈ NA, u ∈ e) := by
    intro e he; obtain ⟨K, hKS, heK⟩ := Finset.mem_biUnion.mp he
    obtain ⟨heHit, ⟨u, hue, huK⟩⟩ := Finset.mem_filter.mp heK
    obtain ⟨heE, v, hve, hvK⟩ := Finset.mem_filter.mp heHit
    have hadj : G.Adj v u := (shadowGraph_adj_iff_exists_mem hrank).mpr
      ⟨fun heq ↦ huK (heq ▸ hvK), e, mem_edgeFinset.mp heE,
        hve, hue⟩
    have huA : u ∈ A := by
      rcases gallaiEdmonds_adj_mem_comp_or_A (hS_sub K hKS) hvK (Finset.mem_univ u) hadj with
        huK' | huA
      · exact (huK huK').elim
      · exact huA
    exact Finset.mem_filter.mpr ⟨heE, u, Finset.mem_filter.mpr ⟨huA, K, hKS, v, hvK, hadj⟩, hue⟩
  -- Charge crossing edges to the unit coverage of neighboring vertices.
  have hcross : (∑ K ∈ S, ∑ e ∈ edgeCross K, f e) ≤ (NA.card : ℝ) := by
    rw [← Finset.sum_biUnion hcross_disj]
    have h1 : (∑ e ∈ S.biUnion edgeCross, f e) ≤
        ∑ e ∈ (edgeFinset H).filter (fun e ↦ ∃ u ∈ NA, u ∈ e), f e :=
      Finset.sum_le_sum_of_subset_of_nonneg hcross_sub fun e he _ ↦
        hf.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
    have h2 : (∑ e ∈ (edgeFinset H).filter (fun e ↦ ∃ u ∈ NA, u ∈ e), f e) ≤
        ∑ u ∈ NA, vertexCoverWeight H f u := by
      rw [Finset.sum_filter]
      have hswap : (∑ u ∈ NA, vertexCoverWeight H f u) =
          ∑ e ∈ edgeFinset H, ∑ u ∈ NA, if u ∈ e then f e else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ vertexCoverWeight_eq_sum_ite H f u
      rw [hswap]; refine Finset.sum_le_sum fun e he ↦ ?_; split_ifs with hex
      · obtain ⟨u₀, hu₀NA, hu₀e⟩ := hex
        conv_lhs => rw [show f e = if u₀ ∈ e then f e else 0 by simp [hu₀e]]
        exact Finset.single_le_sum (f := fun u ↦ if u ∈ e then f e else 0)
          (fun u _ ↦ by split_ifs <;> [exact hf.1 e (mem_edgeFinset.mp he); exact le_rfl]) hu₀NA
      · exact Finset.sum_nonneg fun u _ ↦ by
          split_ifs <;> [exact hf.1 e (mem_edgeFinset.mp he); exact le_rfl]
    have h3 : (∑ u ∈ NA, vertexCoverWeight H f u) = (NA.card : ℝ) := by
      rw [Finset.sum_congr rfl (fun u _ ↦ hf.2 u (hspan ▸ Set.mem_univ u))]
      simp
    exact h1.trans (h2.trans_eq h3)
  have hcost : (∑ K ∈ S, ∑ e ∈ hits K, cost e.ncard * f e) ≤ penalty H f := by
    rw [← Finset.sum_biUnion hhits_disj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e he _ ↦
      mul_nonneg (cost_nonneg _) (hf.1 e (mem_edgeFinset.mp he))
    intro e he
    obtain ⟨K, _, heK⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp heK).1
  change (S.card : ℝ) ≤ (NA.card : ℝ) + penalty H f
  rw [add_comm]
  refine le_trans ?_ (add_le_add hcost hcross)
  rw [← Finset.sum_add_distrib, show (S.card : ℝ) = ∑ _ ∈ S, (1 : ℝ) by simp]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  refine (hS_high K hK).trans ((penalty_trace_le hrank hf (K : Set V)).trans_eq ?_)
  rw [Finset.sum_add_distrib]
  unfold edgeCross
  conv_rhs => rhs; rw [Finset.sum_filter]

end Papers.arxiv_2606_16921
