module

public import GeneralPosition.Ticket

@[expose] public section

open Finset Classical
namespace Cascade.Failure
noncomputable section
variable {d r k : ℕ} {f : Failure d r k} {J I : Finset (Fin r)}
    {Y Z : Finset (Point d)} {L M : Family d r} {i : Fin r}
    {u v b : Point d} {F G : Resources d r}

theorem Ticket.fresh (hu : f.Ticket J Y L u F) (hi : i ∉ J) : Sum.inl i ∉ F := by
  obtain ⟨I,hI,A,_,rfl,_⟩ := hu
  exact fun h => hi (hI (inl_mem_disjSum.mp h))

theorem Ticket.attach (hl : f.Lists J Y L) (hi : i ∉ J)
    (hM : ∀ j ∈ J, M j = L j) (hZ : J ⊆ I) (hi' : i ∈ I)
    (hs : spare J Y L ⊆ spare I Z M) (hd : Disjoint (M i) Y)
    (hu : f.Ticket J Y L u F) (hv : f.Ticket J Y L v G) (hfg : Disjoint F G)
    {W : Finset (Point d)} (hw : W ⊆ insert u (insert v (M i))) (hb : b ∈ M i)
    (hb' : b ∉ W) {S} (he : Edge f.X f.x W S) :
    f.Ticket I Z M b (insert (Sum.inl i) (F ∪ G)) := by
  obtain ⟨P,hP,A,ha,rfl,hu⟩ := hu
  obtain ⟨Q,hQ,B,hbB,rfl,hv⟩ := hv
  obtain ⟨hu,N,hN⟩ := mem_filter.mp hu
  obtain ⟨hv,O,hO⟩ := mem_filter.mp hv
  let U := P.biUnion L ∪ A
  let V := Q.biUnion L ∪ B
  have hdis : Disjoint P Q := disjoint_left.mpr fun j h h' =>
    disjoint_left.mp hfg (inl_mem_disjSum.mpr h) (inl_mem_disjSum.mpr h')
  have hAB : Disjoint A B := disjoint_left.mpr fun j h h' =>
    disjoint_left.mp hfg (inr_mem_disjSum.mpr h) (inr_mem_disjSum.mpr h')
  have hUV : Disjoint U V := by
    apply disjoint_union_left.mpr
    constructor
    · apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
      rcases mem_union.mp hz' with h|h
      · obtain ⟨l,hl',hz'⟩ := mem_biUnion.mp h
        exact disjoint_left.mp (hl.sep (hP hj) (hQ hl') (fun e =>
          disjoint_left.mp hdis hj (e.symm ▸ hl'))) hz hz'
      exact (mem_sdiff.mp (hbB h)).2 (mem_biUnion.mpr ⟨_,hP hj,hz⟩)
    apply disjoint_union_right.mpr
    refine ⟨disjoint_left.mpr ?_,hAB⟩
    intro z hz hz'
    obtain ⟨j,hj,hm⟩ := mem_biUnion.mp hz'
    exact (mem_sdiff.mp (ha hz)).2 (mem_biUnion.mpr ⟨_,hQ hj,hm⟩)
  have hY : U ∪ V ⊆ Y := union_subset
    (union_subset (biUnion_subset.mpr (hl.shrink hP).sub) (ha.trans sdiff_subset))
    (union_subset (biUnion_subset.mpr (hl.shrink hQ).sub) (hbB.trans sdiff_subset))
  have hn : i ∉ P ∪ Q := fun h => hi ((union_subset hP hQ) h)
  refine ⟨insert i (P ∪ Q),insert_subset hi' ((union_subset hP hQ).trans hZ),A ∪ B,
    (union_subset ha hbB).trans hs,?_,?_⟩
  · ext z
    cases z <;> simp
  have heq : (insert i (P ∪ Q)).biUnion M ∪ (A ∪ B) = M i ∪ (U ∪ V) := by
    rw [biUnion_insert,biUnion_congr rfl (show ∀ j ∈ P ∪ Q, M j = L j from
      fun j h => hM j ((union_subset hP hQ) h)),union_biUnion]
    unfold U V
    ac_rfl
  rw [heq]
  have hj := hN.merge hO hdis (hUV.mono (erase_subset ..) (erase_subset ..))
  have hs' : W ⊆ (M i ∪ (U ∪ V)).erase b := by
    intro z hz
    refine mem_erase.mpr ⟨fun h => hb' (h ▸ hz),?_⟩
    rcases mem_insert.mp (hw hz) with rfl|h
    · exact mem_union_right _ (mem_union_left _ hu)
    rcases mem_insert.mp h with rfl|h
    · exact mem_union_right _ (mem_union_right _ hv)
    exact mem_union_left _ h
  have hr : U.erase u ∪ V.erase v ⊆ (M i ∪ (U ∪ V)).erase b \ W := by
    intro z hz
    have hu' := (union_subset_union (erase_subset u U) (erase_subset v V)) hz
    have hnz : z ∉ M i := disjoint_right.mp hd (hY hu')
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => hnz (e.symm ▸ hb),
      mem_union_right _ hu'⟩,?_⟩
    intro h
    rcases mem_insert.mp (hw h) with rfl|h
    · rcases mem_union.mp hz with h|h
      · exact (mem_erase.mp h).1 rfl
      exact disjoint_left.mp hUV hu (mem_erase.mp h).2
    rcases mem_insert.mp h with rfl|h
    · rcases mem_union.mp hz with h|h
      · exact disjoint_right.mp hUV hv (mem_erase.mp h).2
      exact (mem_erase.mp h).1 rfl
    exact hnz h
  refine mem_filter.mpr ⟨mem_union_left _ hb,?_⟩
  rw [← erase_insert hn] at hj
  exact ⟨_,hj.add hs' hr he⟩

end
end Cascade.Failure
