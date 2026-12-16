module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

/- Uses Google DeepMind’s Berger–Holzman development (Apache 2.0).
A sole dispensable component is excluded before looking for a crossing. -/

public import West.RepairSeq
public import West.PartialCover

public section

namespace Papers.arxiv_2606_16921.Repair

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def unmatchedOn_def matchedOn_add_unmatchedOn)

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable {H : Hypergraph V} {x : V}

lemma bounds (hr : Reach H x G) : initialShadowGraph H x ≤ G ∧ G ≤ shadowGraph H := by
  induction hr with
  | initial => exact ⟨le_rfl, initialShadowGraph_le_shadowGraph H x⟩
  | step _ h ih =>
    refine ⟨le_trans ih.1 (step_mono h), ?_⟩
    obtain ⟨-, u, w, he, -, rfl, -⟩ := h
    refine sup_le ih.2 ?_
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
    obtain ⟨h, hn⟩ := hab
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact shadowGraph_adj_iff.mpr
        ⟨hn, _, he, by simp [Set.ncard_pair hn], by simp, by simp⟩
    · exact shadowGraph_adj_iff.mpr
        ⟨hn, _, he, by simp [Set.ncard_pair hn.symm], by simp, by simp⟩

omit [Fintype V] in
lemma singleton [Finite V] (hc : IsWestCounterexample H) {f : Set V → ℝ}
    (hf : IsExactFracEdgeCover H f) (hp : penalty H f < 1)
    (hx : ∀ v, lowWeightAt H f v ≤ lowWeightAt H f x)
    (v : V) (hs : Stay (initialShadowGraph H x) {v}) : False := by
  classical
  have hm {e : Set V} (he : e ∈ edgeFinset H) (hv : v ∈ e) :
      (e.ncard = 1 ∨ e.ncard = 2) ∧ (x ∈ e → e = {v}) := by
    have hsub (w : V) (hw : w ∈ e) (h : x ∈ e ∨ e.ncard = 3) : w = v := by
      by_contra hne
      have hadj : (initialShadowGraph H x).Adj v w := by
        have hl := (hc.2.2.1 e (mem_edgeFinset.mp he)).2
        by_cases h3 : e.ncard = 3
        · exact initialShadowGraph_adj_of_mem_threeShadow (mk_mem_threeShadow_iff.mpr
            ⟨(Ne.symm hne), e, mem_edgeFinset.mp he, h3, hv, hw⟩)
        have heq : ({v,w} : Set V) = e :=
          Set.eq_of_subset_of_ncard_le (Set.insert_subset hv (Set.singleton_subset_iff.mpr hw))
            (by rw [Set.ncard_pair (Ne.symm hne)]; omega)
        have hx' : x ∈ ({v,w} : Set V) := heq.symm ▸ h.resolve_right h3
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
        exact initialShadowGraph_adj_iff.mpr ⟨(Ne.symm hne), Or.inl
          ⟨heq.symm ▸ mem_edgeFinset.mp he, hx'.imp Eq.symm Eq.symm⟩⟩
      exact hne (Finset.mem_singleton.mp (hs (Finset.mem_singleton_self _) hadj))
    have heq (h : x ∈ e ∨ e.ncard = 3) : e = {v} :=
      Set.Subset.antisymm (fun w hw ↦ hsub w hw h) (Set.singleton_subset_iff.mpr hv)
    refine ⟨?_, fun h ↦ heq (Or.inl h)⟩
    have hl := (hc.2.2.1 e (mem_edgeFinset.mp he)).2
    have hpos := (Set.ncard_pos (Set.toFinite e)).mpr (show e.Nonempty from ⟨v,hv⟩)
    by_cases h3 : e.ncard = 3
    · simp [heq (Or.inr h3)]
    · omega
  have hv : lowWeightAt H f v = 1 := by
    rw [← hf.2 v (hc.1 ▸ Set.mem_univ v), vertexCoverWeight_def, lowWeightAt_def]
    congr 1
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩, fun h ↦ ⟨h.1,(hm h.1 h.2).1,h.2⟩⟩
  have hb := hx v
  by_cases he : x = v
  · subst x
    apply hp.not_ge
    rw [← hv, lowWeightAt_def, Finset.sum_filter]
    refine Finset.sum_le_sum fun e he ↦ ?_
    split_ifs with h
    · simp [(hm he h.2).2 h.2, cost]
    · exact mul_nonneg (cost_nonneg _) (hf.1 e (mem_edgeFinset.mp he))
  have hle : lowWeightAt H f v + lowWeightAt H f x ≤ (3/2) * penalty H f := by
    rw [lowWeightAt_def, lowWeightAt_def, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, penalty, Finset.mul_sum]
    refine Finset.sum_le_sum fun e h ↦ ?_
    have hn := hf.1 e (mem_edgeFinset.mp h)
    split_ifs with hv' hx' hx'
    · exact (he (Set.mem_singleton_iff.mp ((hm h hv'.2).2 hx'.2 ▸ hx'.2))).elim
    · rcases hv'.1 with ha | ha <;> norm_num [cost, ha] <;> linarith
    · rcases hx'.1 with ha | ha <;> norm_num [cost, ha] <;> linarith
    · simp only [add_zero]; exact mul_nonneg (by norm_num) (mul_nonneg (cost_nonneg _) hn)
  linarith

end Papers.arxiv_2606_16921.Repair

namespace Papers.arxiv_2606_16921

open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

/-- A one-component decomposition cannot occur in the admissible sequence. -/
theorem west_A_pos {V : Type*} [Fintype V] {H : Hypergraph V}
    (hc : IsWestCounterexample H) {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f)
    (hp : penalty H f < 1) {x : V} (hx : ∀ v, lowWeightAt H f v ≤ lowWeightAt H f x)
    {G : SimpleGraph V} (hr : Reach H x G) (_hnfc : ¬ G.IsFactorCritical)
    (hd : (G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card) :
    1 ≤ (G.gallaiEdmondsA Finset.univ).card := by
  classical
  by_contra! ha
  have hA := Finset.card_eq_zero.mp (show (G.gallaiEdmondsA Finset.univ).card = 0 by omega)
  have h1 : (G.gallaiEdmondsComps Finset.univ).card = 1 := by omega
  obtain ⟨K,hK⟩ := Finset.card_eq_one.mp h1
  have hk : K ∈ G.gallaiEdmondsComps Finset.univ := by simp [hK]
  have hD := (G.gallaiEdmondsComps_props Finset.univ).2.2.2
  rw [hK, Finset.singleton_biUnion, id_eq] at hD
  have hs : Repair.Stay G K := by
    intro u v hu huv
    exact (gallaiEdmonds_adj_mem_comp_or_A hk hu (Finset.mem_univ _) huv).resolve_right
      (by simp [hA])
  have ht := (G.gallai_edmonds_structure Finset.univ).1 K hk
  obtain ⟨hge,hle⟩ := Repair.bounds hr
  have hcard : 1 < K.card := by
    by_contra! hh
    obtain ⟨_, hh'⟩ := ht
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (show K.card = 1 by omega)
    exact Repair.singleton hc hf hp hx v (fun _ _ hu huv ↦ hs hu (hge huv))
  have hodd := hc.odd_natCard
  rw [Nat.card_eq_fintype_card] at hodd
  have hsave := Repair.saving_cut hc.2.2.1 hr hs hodd ht
    (by rw [← hD]) hcard (gallaiEdmonds_comp_isFactorCritical hk)
  obtain ⟨U,hU,hu,huc⟩ := exists_finset_subset_edgeSet_cover_of_traceSubtype
    (K : Set V) (show (K : Set V) ⊆ V(H) by rw [hc.1]; exact Set.subset_univ _) hc.2.1
  obtain ⟨m,hm,hmc⟩ := (exists_isPerfectMatching_iff_exists_isMatchOn G _).mp
    (gallaiEdmonds_C_has_perfectMatching G Finset.univ)
  obtain ⟨W,hW,hw,hwc⟩ := west_full_cover hle hm hmc
  have hcov : IsEdgeCover H (↑(U ∪ W) : Set (Set V)) := by
    rw [Finset.coe_union]
    refine ⟨Set.union_subset hU hW, fun v _ ↦ ?_⟩
    rw [Set.sUnion_union]
    by_cases hv : v ∈ K
    · exact Or.inl (hu hv)
    · exact Or.inr (hw (mem_gallaiEdmondsC.mpr ⟨Finset.mem_univ _, by rwa [← hD], by simp [hA]⟩))
  apply hc.2.2.2.2.2
  refine (edgeCoverNum_le_of_isEdgeCover hcov).trans ?_
  have hsum := gallaiEdmonds_card_sum G Finset.univ
  rw [← hD, Finset.card_univ] at hsum
  rw [Nat.card_eq_fintype_card]
  have hunion := Finset.card_union_le U W
  omega

end Papers.arxiv_2606_16921
