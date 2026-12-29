module

public import GeneralPosition.Front

@[expose] public section

open Finset Classical
namespace Cascade.Failure
noncomputable section

abbrev Resources (d r : ℕ) := Finset (Fin r ⊕ Point d)
variable {d r k : ℕ} {f : Failure d r k} {J I : Finset (Fin r)}
    {Y Z : Finset (Point d)} {L M : Family d r} {i : Fin r}
    {u v : Point d} {F G : Resources d r}

-- A local rearrangement changes only the named lists, using their
-- labels and the named spare points. Disjoint tickets can be combined.
def Ticket (f : Failure d r k) (J : Finset (Fin r)) (Y : Finset (Point d))
    (L : Family d r) (u : Point d) (F : Resources d r) :=
  ∃ I ⊆ J, ∃ A ⊆ spare J Y L, F = I.disjSum A ∧ u ∈ f.strict I (I.biUnion L ∪ A)

theorem Lists.ticket (_h : f.Lists J Y L) (hu : u ∈ spare J Y L) :
    f.Ticket J Y L u {Sum.inr u} := by
  refine ⟨∅,empty_subset _,{u},singleton_subset_iff.mpr hu,by simp,?_⟩
  exact mem_filter.mpr ⟨by simp,L,⟨by simp,by simp⟩,by simp⟩

theorem Ticket.strict (h : f.Ticket J Y L u F) (hl : f.Lists J Y L) :
    u ∈ f.strict J Y := by
  obtain ⟨I,hi,A,ha,_,hu⟩ := h
  obtain ⟨hu,M,hm⟩ := mem_filter.mp hu
  have hI : I.biUnion L ⊆ Y := biUnion_subset.mpr (hl.shrink hi).sub
  have hy := union_subset hI (ha.trans sdiff_subset)
  let K := J \ I
  have hk : K ⊆ J := sdiff_subset
  have hd : Disjoint (I.biUnion L ∪ A) (K.biUnion L) := by
    apply disjoint_right.mpr
    intro z hz hz'
    obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
    rcases mem_union.mp hz' with h|h
    · exact (mem_sdiff.mp ((hl.rest hi).sub j hj hz)).2 h
    exact (mem_sdiff.mp (ha h)).2 (mem_biUnion.mpr ⟨j,hk hj,hz⟩)
  have hh := hl.shrink hk
  have hK : f.Lists K (K.biUnion L) L :=
    ⟨⟨fun i h => subset_biUnion_of_mem L h,hh.sep⟩,hh.edge⟩
  have he := hm.merge hK (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha) (hd.mono_left (erase_subset ..))
  unfold K at he
  rw [union_sdiff_of_subset hi] at he
  have hy' : (I.biUnion L ∪ A).erase u ∪ K.biUnion L ⊆ Y.erase u :=
    union_subset (erase_subset_erase _ hy) (fun z hz => mem_erase.mpr
      ⟨fun eq => disjoint_left.mp hd hu (eq ▸ hz),biUnion_subset.mpr hh.sub hz⟩)
  exact mem_filter.mpr ⟨hy hu,_,he.toWithin.mono hy',he.edge⟩

theorem Ticket.extend (h : f.Ticket J Y L u F) (hj : J ⊆ I)
    (hm : ∀ j ∈ J, M j = L j) (hs : spare J Y L ⊆ spare I Z M) :
    f.Ticket I Z M u F := by
  obtain ⟨K,hk,A,ha,he,hu⟩ := h
  refine ⟨K,hk.trans hj,A,ha.trans hs,he,?_⟩
  rwa [biUnion_congr rfl (show ∀ j ∈ K, M j = L j from fun j h => hm j (hk h))]

end
end Cascade.Failure
