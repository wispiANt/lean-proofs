module

public import West.PartialPack

/-! # Extending a cover outside a tight family -/

public section
namespace Papers.arxiv_2606_16921
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

universe u
variable {V : Type u} [Fintype V] {H : Hypergraph V} {G : SimpleGraph V}
    {f : Set V → ℝ} {S : Finset (Finset V)}

theorem west_outside [DecidableEq V] (hmin : IsMinimalWestCounterexample H)
    (hf : IsExactFracEdgeCover H f) (hle : G ≤ shadowGraph H) (hnfc : ¬ G.IsFactorCritical)
    (hS : S ⊆ westHighComps H f G) {d : ℕ}
    (hd : ∀ T ⊆ westHighComps H f G,
      T.card + (westCompNeighborsA G S).card ≤ (westCompNeighborsA G T).card + S.card + d)
    (hgap : (G.gallaiEdmondsA Finset.univ).card + S.card + 2 * d <
      (G.gallaiEdmondsComps Finset.univ).card + (westCompNeighborsA G S).card)
    (C : Finset (Set V)) (hC : (C : Set (Set V)) ⊆ E(H))
    (hc : (↑(S.biUnion id ∪ westCompNeighborsA G S) : Set V) ⊆ ⋃₀ (C : Set (Set V))) :
    (S.biUnion id ∪ westCompNeighborsA G S).card < 2 * C.card := by
  classical
  let N := westCompNeighborsA G S
  let A := G.gallaiEdmondsA Finset.univ
  let R := G.gallaiEdmondsComps Finset.univ
  let U := R \ S
  let X := U.filter (westIsHighComp H f)
  let Y := A \ N
  have hSC : S ⊆ R := fun _ h ↦ (Finset.mem_filter.mp (hS h)).1
  have hNA : N ⊆ A := Finset.filter_subset _ _
  have hhall : ∀ T ⊆ X, T.card ≤
      (Y.filter fun a ↦ ∃ K ∈ T, ∃ v ∈ K, G.Adj v a).card + d := by
    intro T ht
    have hdis : Disjoint T S := Finset.disjoint_left.mpr fun _ h ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (ht h)).1).2
    have hT : T ⊆ westHighComps H f G := by
      intro K hk
      obtain ⟨hu, hh⟩ := Finset.mem_filter.mp (ht hk)
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hh⟩
    have h := hd (T ∪ S) (Finset.union_subset hT hS)
    rw [Finset.card_union_of_disjoint hdis] at h
    have hn : westCompNeighborsA G (T ∪ S) ⊆
        (Y.filter fun a ↦ ∃ K ∈ T, ∃ v ∈ K, G.Adj v a) ∪ N := by
      intro a ha
      by_cases h : a ∈ N
      · exact Finset.mem_union_right _ h
      obtain ⟨haA, K, hk, hv⟩ := Finset.mem_filter.mp ha
      rcases Finset.mem_union.mp hk with ht | hs
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨haA, h⟩, K, ht, hv⟩)
      · exact (h (Finset.mem_filter.mpr ⟨haA, K, hs, hv⟩)).elim
    have := (Finset.card_le_card hn).trans (Finset.card_union_le _ _)
    change T.card + S.card + N.card ≤ _ at h
    omega
  obtain ⟨B, hb, φ, hinj, hy, hφ, hm⟩ := west_match (G := G) (U := X) (Y := Y) (d := d) hhall
  have hbu : B ⊆ U := hb.trans (Finset.filter_subset _ _)
  have hbh : B ⊆ westHighComps H f G := fun K hk ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp (hbu hk)).1, (Finset.mem_filter.mp (hb hk)).2⟩
  obtain ⟨P, hP, hp, hpa, hpn⟩ := west_pack hmin hf hle hnfc
    (show U ⊆ R from Finset.sdiff_subset) hbu hbh φ hφ
  change 2 * P.card + U.card ≤ (∑ K ∈ U, K.card) + 2 * X.card at hpn
  let J := Finset.univ.image φ
  have hj : J ⊆ Y := by
    intro a ha
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp ha
    exact hy K
  have hjn : J.card = B.card := by
    rw [show J = Finset.univ.image φ from rfl, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_coe]
  choose e he hv using fun a : V ↦ hmin.1.2.1 a (hmin.1.1 ▸ Set.mem_univ a)
  let L := (Y \ J).image e
  obtain ⟨m, hmC, hmc⟩ :=
    (exists_isPerfectMatching_iff_exists_isMatchOn G (gallaiEdmondsC G Finset.univ)).mp
      (gallaiEdmonds_C_has_perfectMatching G Finset.univ)
  obtain ⟨Q, hQ, hq, hqn⟩ := west_full_cover hle hmC hmc
  obtain ⟨_, _, hdis, hun⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hfull : IsEdgeCover H (↑(C ∪ P ∪ L ∪ Q) : Set (Set V)) := by
    simp only [Finset.coe_union]
    refine ⟨Set.union_subset (Set.union_subset (Set.union_subset hC hP) ?_) hQ, ?_⟩
    · intro z hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
      exact he a
    · rw [Set.sUnion_union, Set.sUnion_union, Set.sUnion_union]
      intro a _
      by_cases hd : a ∈ G.gallaiEdmondsD Finset.univ
      · obtain ⟨K, hk, ha⟩ := Finset.mem_biUnion.mp (hun.symm ▸ hd)
        by_cases hs : K ∈ S
        · exact Or.inl (Or.inl (Or.inl (hc (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨K, hs, ha⟩)))))
        · exact Or.inl (Or.inl (Or.inr (hp K (Finset.mem_sdiff.mpr ⟨hk, hs⟩) ha)))
      by_cases ha : a ∈ A
      · by_cases hn : a ∈ N
        · exact Or.inl (Or.inl (Or.inl (hc (Finset.mem_union_right _ hn))))
        by_cases hj : a ∈ J
        · obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hj
          exact Or.inl (Or.inl (Or.inr (hpa K)))
        exact Or.inl (Or.inr ⟨e a, Finset.mem_image.mpr
          ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, hn⟩, hj⟩, rfl⟩, hv a⟩)
      exact Or.inr (hq (mem_gallaiEdmondsC.mpr ⟨Finset.mem_univ _, hd, ha⟩))
  have hbad := hmin.1.2.2.2.2.2
  rw [Nat.card_eq_fintype_card] at hbad
  have hsize := edgeCoverNum_le_of_isEdgeCover hfull
  have h1 := Finset.card_union_le C P
  have h2 := Finset.card_union_le (C ∪ P) L
  have h3 := Finset.card_union_le (C ∪ P ∪ L) Q
  have h4 : L.card ≤ (Y \ J).card := Finset.card_image_le
  have h5 : (Y \ J).card + J.card = Y.card := Finset.card_sdiff_add_card_eq_card hj
  have h6 : Y.card + N.card = A.card := Finset.card_sdiff_add_card_eq_card hNA
  have h7 : U.card + S.card = R.card := Finset.card_sdiff_add_card_eq_card hSC
  have h8 : (∑ K ∈ U, K.card) + (∑ K ∈ S, K.card) =
      (G.gallaiEdmondsD Finset.univ).card := by
    rw [← hun, Finset.card_biUnion hdis]
    exact Finset.sum_sdiff hSC
  have h9 := gallaiEdmonds_card_sum G Finset.univ
  rw [Finset.card_univ] at h9
  have h10 := Finset.card_union_le (S.biUnion id) N
  have h11 : (S.biUnion id).card = ∑ K ∈ S, K.card :=
    Finset.card_biUnion fun _ h _ h' hn ↦ hdis (hSC h) (hSC h') hn
  change A.card + S.card + 2 * d < R.card + N.card at hgap
  change (G.gallaiEdmondsD Finset.univ).card + A.card + _ = _ at h9
  change (S.biUnion id ∪ N).card < 2 * C.card
  omega

end Papers.arxiv_2606_16921
