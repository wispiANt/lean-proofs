module

public import West.PartialBase
public import West.Induction
public import West.PartialCover

/-! # Block savings in the two-pair case -/

public section
namespace Papers.arxiv_2606_16921
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

universe u
variable {V : Type u} [Fintype V] {H : Hypergraph V} {G : SimpleGraph V}

open Classical in
lemma west_block_card [DecidableEq V] (X : Finset (Finset V))
    (hX : X ⊆ G.gallaiEdmondsComps Finset.univ) :
    (X.biUnion id ∪ westCompNeighborsA G X).card =
      (∑ K ∈ X, K.card) + (westCompNeighborsA G X).card := by
  classical
  obtain ⟨hb, _, hd, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hdis : Disjoint (X.biUnion id) (westCompNeighborsA G X) := by
    refine Finset.disjoint_left.mpr fun v hv ha ↦ ?_
    obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
      ((hb K (hX hK)).2.1 hvK) (Finset.mem_filter.mp ha).1
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_biUnion (show (X : Set (Finset V)).PairwiseDisjoint id from
      fun _ h _ h' hne ↦ hd (hX h) (hX h') hne)]
  rfl

open Classical in
private lemma block_cover (hmin : IsMinimalWestCounterexample H)
    (hG_le : G ≤ shadowGraph H) (U : Finset (Finset V))
    (hU : U ⊆ G.gallaiEdmondsComps Finset.univ)
    (hu : U.card = 2) (hnu : (westCompNeighborsA G U).card = 1) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧
      (↑(U.biUnion id ∪ westCompNeighborsA G U) : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧
      2 * C.card ≤ (U.biUnion id ∪ westCompNeighborsA G U).card + 1 := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hnu
  have hm : a ∈ westCompNeighborsA G U := by simp [ha]
  obtain ⟨_, K, hK, v, hv, hvadj⟩ := Finset.mem_filter.mp hm
  obtain ⟨_, e, he, _, hve, hae⟩ := shadowGraph_adj_iff.mp (hG_le hvadj)
  obtain ⟨C, hC, hc, hcsize⟩ := west_component_cover hG_le (hU hK) hv he hve
  obtain ⟨L, hL⟩ := Finset.card_eq_one.mp (show (U.erase K).card = 1 by
    rw [Finset.card_erase_of_mem hK, hu])
  have hLU : L ∈ U.erase K := by simp [hL]
  obtain ⟨hne, hLU'⟩ := Finset.mem_erase.mp hLU
  obtain ⟨w, hw⟩ := ((G.gallaiEdmondsComps_props Finset.univ).1 L (hU hLU')).1
  obtain ⟨d, hd, hwd⟩ := hmin.1.2.1 w (hmin.1.1 ▸ Set.mem_univ w)
  obtain ⟨D, hD, hdcover, hdsize⟩ := west_component_cover hG_le (hU hLU') hw hd hwd
  have heq : U = {K, L} := by rw [← hL, Finset.insert_erase hK]
  refine ⟨C ∪ D, ?_, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hC hD
  · rw [ha, heq, Finset.coe_union C D, Set.sUnion_union]
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, id_eq] at hz
    rcases hz with ⟨B, rfl | rfl, h⟩ | rfl
    · exact Or.inl (hc (Or.inl h))
    · exact Or.inr (hdcover (Or.inl h))
    · exact Or.inl (hc (Or.inr hae))
  · rw [west_block_card U hU, hnu, heq, Finset.sum_pair hne.symm]
    have := Finset.card_union_le C D
    omega

open Classical in
/-- For two pairs of components with separate singleton neighborhoods, either block must
cost at least one. A saving on one block would offset the extra edge on the other. -/
theorem west_block (hmin : IsMinimalWestCounterexample H)
    {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f)
    (hG_le : G ≤ shadowGraph H) {S : Finset (Finset V)} (hS : S ⊆ westHighComps H f G)
    (hcard : S.card = (westCompNeighborsA G S).card + 2) (hs4 : S.card = 4)
    (hW : ∀ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) →
      (↑(S.biUnion id ∪ westCompNeighborsA G S) : Set V) ⊆ ⋃₀ (C : Set (Set V)) →
      (S.biUnion id ∪ westCompNeighborsA G S).card < 2 * C.card)
    (T : Finset (Finset V)) (hTS : T ⊆ S) (ht : T.card = 2)
    (hnt : (westCompNeighborsA G T).card = 1)
    (hns : (westCompNeighborsA G (S \ T)).card = 1) :
    westIsHighComp H f (T.biUnion id ∪ westCompNeighborsA G T) := by
  classical
  let B := fun X : Finset (Finset V) ↦ X.biUnion id ∪ westCompNeighborsA G X
  let U := S \ T
  have hcomp : S ⊆ G.gallaiEdmondsComps Finset.univ := fun _ h ↦ (Finset.mem_filter.mp (hS h)).1
  have hU : U ⊆ S := Finset.sdiff_subset
  have hu : U.card = 2 := by rw [Finset.card_sdiff_of_subset hTS, hs4, ht]
  have hsum : (B S).card = (B T).card + (B U).card := by
    dsimp only [B]
    rw [west_block_card S hcomp, west_block_card T (hTS.trans hcomp),
      west_block_card U (hU.trans hcomp), hnt]
    have h := Finset.sum_sdiff hTS (f := fun K ↦ K.card)
    dsimp only [U]
    omega
  have ho : Odd (B T).card := by
    obtain ⟨K, L, hne, heq⟩ := Finset.card_eq_two.mp ht
    obtain ⟨hodd, _⟩ := G.gallai_edmonds_structure Finset.univ
    obtain ⟨m, hm⟩ := hodd K (hcomp (hTS (by simp [heq])))
    obtain ⟨n, hn⟩ := hodd L (hcomp (hTS (by simp [heq])))
    dsimp only [B]
    rw [west_block_card T (hTS.trans hcomp), hnt, heq, Finset.sum_pair hne]
    exact ⟨m + n + 1, by omega⟩
  have hlt : (B T).card < Nat.card V := by
    have hpos : 0 < (B U).card := by
      dsimp only [B]
      rw [west_block_card U (hU.trans hcomp)]
      dsimp only [U]
      omega
    have h := Finset.card_le_univ (B S)
    rw [Nat.card_eq_fintype_card]
    omega
  by_contra hn
  let X : Set V := B T
  have hsub : X ⊆ V(H) := by rw [hmin.1.1]; exact Set.subset_univ _
  have hX : Nat.card X = (B T).card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hs := hmin.smaller (traceSubtype H X) (by omega) (hX.symm ▸ ho)
    (traceSubtype_isSpanning_of_subset hsub) (IsEdgeCovering.traceSubtype hmin.1.2.1 X)
    (HasMaxRankLe.traceSubtype hmin.1.2.2.1 X)
    ⟨_, IsExactFracEdgeCover.traceWeight hf X, lt_of_not_ge hn⟩
  rw [hX] at hs
  obtain ⟨C, hC, hc, hcsize⟩ := exists_finset_subset_edgeSet_cover_of_traceSubtype X hsub hmin.1.2.1
  obtain ⟨D, hD, hd, hdsize⟩ := block_cover hmin hG_le U (hU.trans hcomp) hu hns
  have hbig : (B S).card < 2 * (C ∪ D).card := by
    apply hW _ (by rw [Finset.coe_union]; exact Set.union_subset hC hD)
    rw [Finset.coe_union C D, Set.sUnion_union]
    intro v hv
    have hsplit : ∀ K ∈ S, K ∈ T ∨ K ∈ U := fun K hK ↦
      or_iff_not_imp_left.mpr fun h ↦ Finset.mem_sdiff.mpr ⟨hK, h⟩
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp h
      rcases hsplit K hK with hT | hU'
      · exact Or.inl (hc (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨K, hT, hvK⟩))))
      · exact Or.inr (hd (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨K, hU', hvK⟩))))
    · obtain ⟨ha, K, hK, hp⟩ := Finset.mem_filter.mp h
      rcases hsplit K hK with hT | hU'
      · exact Or.inl (hc (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ha, K, hT, hp⟩))))
      · exact Or.inr (hd (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ha, K, hU', hp⟩))))
  change 2 * D.card ≤ (B U).card + 1 at hdsize
  obtain ⟨m, hm⟩ := ho
  have := Finset.card_union_le C D
  omega

end Papers.arxiv_2606_16921
