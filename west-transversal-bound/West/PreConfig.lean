module

public import West.SyntheticConfig
public import Papers.arxiv_2606_16921.MinimalCounterexample

/-! # The two singleton components force the common pair of the substitution -/

public section
namespace Papers.arxiv_2606_16921

open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

variable {V : Type*} {H : Hypergraph V} {G : SimpleGraph V}
  {f : Set V → ℝ} {x y z a b : V}

private theorem triple_at_of_low [Finite V] (hs : IsSpanning H) (hr : HasMaxRankLe H 3)
    (hf : IsExactFracEdgeCover H f) (hl : lowWeightAt H f y < 1) :
    ∃ e ∈ H.edgeSet, e.ncard = 3 ∧ y ∈ e := by
  classical
  by_contra! h
  have eq : lowWeightAt H f y = vertexCoverWeight H f y := by
    rw [lowWeightAt_def, vertexCoverWeight_def]
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_edgeFinset]
    refine ⟨fun t => ⟨t.1, t.2.2⟩, fun t => ⟨t.1, ?_, t.2⟩⟩
    have hle := (hr e t.1).2
    have hpos := (Set.ncard_pos (Set.toFinite e)).mpr ⟨y, t.2⟩
    have hne : e.ncard ≠ 3 := fun he => h e t.1 he t.2
    omega
  exact hl.ne (eq.trans (hf.2 y (by rw [show H.vertexSet = Set.univ from hs]; trivial)))

theorem west_preconfig [Fintype V] [DecidableEq V]
    (hs : IsSpanning H) (hr : HasMaxRankLe H 3) (hf : IsExactFracEdgeCover H f)
    (hx : ∀ v, lowWeightAt H f v ≤ lowWeightAt H f x)
    (hg : initialShadowGraph H x ≤ G) (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hy : {y} ∈ G.gallaiEdmondsComps Finset.univ)
    (hz : {z} ∈ G.gallaiEdmondsComps Finset.univ)
    (hab : a ≠ b) (hA : G.gallaiEdmondsA Finset.univ = {a,b})
    (hb : lowWeightAt H f x < 1) :
    SyntheticPreConfig H y z a b ∧
    (∀ e ∈ H.edgeSet, e.ncard = 2 → (y ∈ e ∨ z ∈ e) → ¬ (a ∈ e ∨ b ∈ e) → x ∉ e) := by
  classical
  have apart (v : V) (hv : {v} ∈ G.gallaiEdmondsComps Finset.univ) : v ≠ a ∧ v ≠ b := by
    have hn : v ∉ G.gallaiEdmondsA Finset.univ :=
      Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
        (((G.gallaiEdmondsComps_props Finset.univ).1 _ hv).2.1 (Finset.mem_singleton_self _))
    rw [hA] at hn
    simpa using hn
  have nbr {v w : V} (hv : {v} ∈ G.gallaiEdmondsComps Finset.univ)
      (hadj : (initialShadowGraph H x).Adj v w) : w = a ∨ w = b := by
    have hw := (gallaiEdmonds_adj_mem_comp_or_A hv (Finset.mem_singleton_self _)
      (Finset.mem_univ _) (hg hadj)).resolve_left
        (fun h => hadj.ne (Finset.mem_singleton.mp h).symm)
    simpa [hA] using hw
  have triple (v : V) (hv : {v} ∈ G.gallaiEdmondsComps Finset.univ)
      {e : Set V} (he : e ∈ H.edgeSet) (h3 : e.ncard = 3) (hve : v ∈ e) :
      e = {v,a,b} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro w hw
      by_cases h : v = w
      · exact Set.mem_insert_iff.mpr (.inl h.symm)
      exact Set.mem_insert_of_mem _ (by
        rw [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact nbr hv (initialShadowGraph_adj_of_mem_threeShadow
          (mk_mem_threeShadow_iff.mpr ⟨h, e, he, h3, hve, hw⟩)))
    · rw [Set.ncard_insert_of_notMem (by simp [(apart v hv).1, (apart v hv).2]),
        Set.ncard_pair hab, h3]
  have exists_triple (v : V) (hv : {v} ∈ G.gallaiEdmondsComps Finset.univ) :
      {v,a,b} ∈ H.edgeSet := by
    obtain ⟨e, he, h3, hv'⟩ := triple_at_of_low hs hr hf ((hx v).trans_lt hb)
    rwa [← triple v hv he h3 hv']
  refine ⟨⟨hyz, (apart y hy).1, (apart y hy).2, (apart z hz).1, (apart z hz).2,
    hab, exists_triple y hy, exists_triple z hz, ?_⟩, ?_⟩
  · rintro e he h3 (h | h)
    · rw [triple y hy he h3 h]; exact Set.subset_insert _ _
    · rw [triple z hz he h3 h]; exact Set.subset_insert _ _
  · intro e he h2 hit hn hxe
    obtain ⟨v, hv, hve, hne⟩ : ∃ v, {v} ∈ G.gallaiEdmondsComps Finset.univ ∧
        v ∈ e ∧ v ≠ x := hit.elim (fun h => ⟨y, hy, h, hxy.symm⟩)
          (fun h => ⟨z, hz, h, hxz.symm⟩)
    have hpair : ({v,x} : Set V) = e :=
      Set.eq_of_subset_of_ncard_le (Set.insert_subset hve (Set.singleton_subset_iff.mpr hxe))
        (by rw [Set.ncard_pair hne, h2])
    have hadj : (initialShadowGraph H x).Adj v x :=
      initialShadowGraph_adj_iff.mpr ⟨hne, .inl ⟨by rwa [hpair], .inr rfl⟩⟩
    rcases nbr hv hadj with h | h
    · exact hn (.inl (h ▸ hxe))
    · exact hn (.inr (h ▸ hxe))

end Papers.arxiv_2606_16921
