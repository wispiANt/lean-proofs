module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import West.PartialCover
public import West.Induction

/- The restriction lemma is adapted from Google DeepMind’s GraphPrelims.lean
under Apache 2.0. Here we also cover the complement of an exposed component. -/

@[expose] public section

namespace Papers.arxiv_2606_16921

open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def even_matchedOn unmatchedOn unmatchedOn_def
  matchedOn_add_unmatchedOn)

universe u
variable {W : Type*}
lemma west_restrict [DecidableEq W] {G : SimpleGraph W}
    {S T : Finset W} {m : W → Option W} (hm : G.IsMatchOn S m)
    (hstay : ∀ x ∈ T, ∃ y ∈ T, m x = some y) :
    let mT : W → Option W := fun x ↦ if x ∈ T then m x else none
    G.IsMatchOn T mT ∧ matchedOn T mT = T.card := by
  dsimp only
  refine ⟨⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ T
    · dsimp only at hxy
      rw [ite_eq_left hx] at hxy
      obtain ⟨y', hy', hxy'⟩ := hstay x hx
      have hyy : y = y' := Option.some.inj (hxy.symm.trans hxy')
      exact ⟨hx, hyy ▸ hy', (hm.1 x y hxy).2.2⟩
    · dsimp only at hxy
      rw [ite_eq_right hx] at hxy; cases hxy
  · by_cases hx : x ∈ T
    · dsimp only at hxy ⊢
      rw [ite_eq_left hx] at hxy
      obtain ⟨y', hy', hxy'⟩ := hstay x hx
      have hyy : y = y' := Option.some.inj (hxy.symm.trans hxy')
      have hyMem : y ∈ T := hyy ▸ hy'
      rw [ite_eq_left hyMem]
      exact hm.2 x y hxy
    · dsimp only at hxy
      rw [ite_eq_right hx] at hxy; cases hxy
  · rw [matchedOn_def]
    congr 1
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hx
    obtain ⟨y, _, hxy⟩ := hstay x hx
    simp [hx, hxy]

variable {V : Type u} {H : Hypergraph V} {G : SimpleGraph V}
  {S K : Finset V} {v : V}

open Classical in
theorem west_cover_complement (hle : G ≤ shadowGraph H) (hd : G.maxMatchedOn S + 1 = S.card)
    (hK : K ∈ G.gallaiEdmondsComps S) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧ (↑(S \ K) : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧
      C.card ≤ (S \ K).card / 2 := by
  classical
  obtain ⟨⟨v, hv⟩, hsub, _⟩ := (G.gallaiEdmondsComps_props S).1 K hK
  obtain ⟨hvS, m, hm, hc, hn⟩ := _root_.SimpleGraph.mem_gallaiEdmondsD.mp (hsub hv)
  have hi := (gallaiEdmonds_maxMatch_restrict_comp_of_out hK hv hm hc (Or.inl hn)).2.2
  have hstay : ∀ x ∈ S \ K, ∃ y ∈ S \ K, m x = some y := by
    intro x hx
    obtain ⟨hxS, hxK⟩ := Finset.mem_sdiff.mp hx
    have hsome : (m x).isSome := by
      cases he : m x with
      | some y => rfl
      | none =>
        have hu : unmatchedOn S m = 1 := by have := matchedOn_add_unmatchedOn S m; omega
        have heq := Finset.card_le_one.mp (show (S.filter fun i ↦ m i = none).card ≤ 1 from hu.le)
          x (Finset.mem_filter.mpr ⟨hxS, he⟩) v (Finset.mem_filter.mpr ⟨hvS, hn⟩)
        exact (hxK (heq.symm ▸ hv)).elim
    obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨y, Finset.mem_sdiff.mpr ⟨(hm.1 x y hxy).2.1, fun hyK ↦ ?_⟩, hxy⟩
    have hyx := hm.2 x y hxy
    have hyv : y ≠ v := by rintro rfl; simp [hn] at hyx
    obtain ⟨z, hz, hyz⟩ := hi y (Finset.mem_erase.mpr ⟨hyv, hyK⟩)
    exact hxK ((Option.some.inj (hyz.symm.trans hyx)) ▸ (Finset.mem_erase.mp hz).2)
  obtain ⟨ht, he⟩ := west_restrict hm hstay
  exact west_full_cover hle ht he

theorem west_expensive [Finite V] (hmin : IsMinimalWestCounterexample H)
    {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f)
    (hle : G ≤ shadowGraph H) (hd : G.maxMatchedOn S + 1 = S.card)
    (hK : K ∈ G.gallaiEdmondsComps S) (hlt : K.card < Nat.card V)
    {B : Finset (Set V)} (hb : (B : Set (Set V)) ⊆ E(H))
    (hbv : ∀ v, v ∉ S → ∃ e ∈ B, v ∈ e) (hbcard : 2 * B.card + S.card ≤ Nat.card V) :
    westIsHighComp H f K := by
  classical
  by_contra hn
  have hs := hmin.1.1
  have hc := hmin.1.2.1
  have hr := hmin.1.2.2.1
  have hk : (K : Set V) ⊆ V(H) := hs ▸ Set.subset_univ _
  have hl := hmin.smaller (traceSubtype H (K : Set V))
    (by simpa [Nat.card_coe_set_eq] using hlt)
    (by simpa [Nat.card_coe_set_eq] using (G.gallai_edmonds_structure S).1 K hK)
    (traceSubtype_isSpanning_of_subset hk) (hc.traceSubtype _) (hr.traceSubtype _)
    ⟨_, hf.traceWeight _, lt_of_not_ge hn⟩
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hl
  obtain ⟨C, hC, hCv, hCc⟩ := exists_finset_subset_edgeSet_cover_of_traceSubtype _ hk hc
  obtain ⟨D, hD, hDv, hDc⟩ := west_cover_complement hle hd hK
  have hcov : IsEdgeCover H (↑(C ∪ D ∪ B) : Set (Set V)) := by
    simp only [Finset.coe_union]
    refine ⟨Set.union_subset (Set.union_subset hC hD) hb, fun x _ ↦ ?_⟩
    rw [Set.sUnion_union, Set.sUnion_union]
    by_cases hx : x ∈ S
    · by_cases hxK : x ∈ K
      · exact Or.inl (Or.inl (hCv hxK))
      · exact Or.inl (Or.inr (hDv (Finset.mem_sdiff.mpr ⟨hx, hxK⟩)))
    · exact Or.inr (hbv x hx)
  apply hmin.1.2.2.2.2.2
  refine (edgeCoverNum_le_of_isEdgeCover hcov).trans ?_
  obtain ⟨hne, hkD, _⟩ := (G.gallaiEdmondsComps_props S).1 K hK
  have hKS : K ⊆ S := fun _ h ↦ (_root_.SimpleGraph.mem_gallaiEdmondsD.mp (hkD h)).1
  rw [Finset.card_sdiff_of_subset hKS] at hDc
  have := Finset.card_le_card hKS
  have := Finset.card_pos.mpr hne
  have := Finset.card_union_le C D
  have := Finset.card_union_le (C ∪ D) B
  omega

end Papers.arxiv_2606_16921
