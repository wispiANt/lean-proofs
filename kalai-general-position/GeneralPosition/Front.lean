module

public import GeneralPosition.Minimum
public import GeneralPosition.Repeats

@[expose] public section

open Finset Classical
namespace Cascade.Failure
noncomputable section
variable {d r k c : ℕ} {f : Failure d r k} {J I : Finset (Fin r)}
    {Y Z : Finset (Point d)} {L M : Family d r}

theorem Lists.shrink (h : f.Lists J Y L) (hi : I ⊆ J) : f.Lists I Y L :=
  ⟨⟨fun i h' => h.sub i (hi h'),fun _ ha _ hb hn => h.sep (hi ha) (hi hb) hn⟩,
    fun i h' => h.edge i (hi h')⟩

theorem Lists.merge (hl : f.Lists I Y L) (hm : f.Lists J Z M) (hi : Disjoint I J)
    (hy : Disjoint Y Z) :
    f.Lists (I ∪ J) (Y ∪ Z) (fun i => if i ∈ I then L i else M i) := by
  constructor
  · constructor
    · intro i h
      split
      · rename_i hn
        exact (hl.sub i hn).trans subset_union_left
      · rename_i hn
        exact (hm.sub i ((mem_union.mp h).resolve_left hn)).trans subset_union_right
    intro a ha b hb hn
    change a ∈ I ∪ J at ha
    change b ∈ I ∪ J at hb
    simp only [Function.onFun]
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · simpa [ha,hb] using hl.sep ha hb hn
    · rw [ite_eq_left ha,ite_eq_right (disjoint_right.mp hi hb)]
      exact hy.mono (hl.sub a ha) (hm.sub b hb)
    · rw [ite_eq_right (disjoint_right.mp hi ha),ite_eq_left hb]
      exact hy.symm.mono (hm.sub a ha) (hl.sub b hb)
    rw [ite_eq_right (disjoint_right.mp hi ha),ite_eq_right (disjoint_right.mp hi hb)]
    exact hm.sep ha hb hn
  intro i h
  split
  · exact hl.edge _ ‹_›
  · exact hm.edge _ ((mem_union.mp h).resolve_left ‹_›)

theorem Lists.rest (hl : f.Lists J Y L) (hi : I ⊆ J) :
    f.Lists (J \ I) (spare I Y L) L := by
  refine ⟨⟨?_,(hl.shrink sdiff_subset).sep⟩,(hl.shrink sdiff_subset).edge⟩
  intro i h u hu
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨hl.sub i h hu,?_⟩
  intro hm
  obtain ⟨j,hj,hu'⟩ := mem_biUnion.mp hm
  exact disjoint_left.mp (hl.sep h (hi hj) (fun he => h' (he.symm ▸ hj))) hu hu'

theorem Lists.recover (hl : f.Lists J Y L) (hi : I ⊆ J) :
    f.strict (J \ I) (spare I Y L) ⊆ f.strict J Y := by
  intro u hu
  obtain ⟨hu,M,hm⟩ := mem_filter.mp hu
  have hI : f.Lists I (I.biUnion L) L :=
    ⟨⟨fun i h => subset_biUnion_of_mem L h,(hl.shrink hi).sep⟩,(hl.shrink hi).edge⟩
  have he := hI.merge hm ((disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha)) (disjoint_left.mpr
    (fun _ hy hz => (mem_sdiff.mp (mem_erase.mp hz).2).2 hy))
  rw [union_sdiff_of_subset hi] at he
  have hs : I.biUnion L ∪ (spare I Y L).erase u ⊆ Y.erase u := by
    apply union_subset _ (erase_subset_erase _ sdiff_subset)
    intro y hy
    exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hu).2 (h ▸ hy),
      (biUnion_subset.mpr (hl.shrink hi).sub) hy⟩
  exact mem_filter.mpr ⟨(mem_sdiff.mp hu).1,_,he.toWithin.mono hs,he.edge⟩

theorem Lists.front (hl : f.Lists J Y L) (hi : I ⊆ J) (hg : Y ⊆ f.X) (hf : f.Floor J Y c) :
    ∃ M, f.Lists J Y M ∧ ∀ i ∈ I, Port f.X f.x c (M i) (f.strict (J \ I) (spare I Y M)) := by
  induction I using Finset.induction_on generalizing J Y L with
  | empty => exact ⟨L,hl,by simp⟩
  | @insert i I hn ih =>
    obtain ⟨hij,hij'⟩ := insert_subset_iff.mp hi
    obtain ⟨M,hm,hm'⟩ := hl.minimum hij hg hf
    have hi' : I ⊆ J.erase i := fun j hj =>
      mem_erase.mpr ⟨fun (he : j = i) => hn (he ▸ hj),hij' hj⟩
    obtain ⟨S,hS⟩ := hm.edge i hij
    obtain ⟨N,hN,hN'⟩ := ih (hm.remove hij) hi' (sdiff_subset.trans hg)
      (hf.remove (hm.sub i hij) hS Subset.rfl)
    refine ⟨_,hN.add (hm.sub i hij) Subset.rfl hS,?_⟩
    have he : J \ insert i I = J.erase i \ I := by ext; simp; tauto
    have hz : spare (insert i I) Y (Function.update N i (M i)) = spare I (Y \ M i) N := by
      unfold spare
      rw [biUnion_insert,Function.update_self,biUnion_congr rfl (show ∀ j ∈ I,
        Function.update N i (M i) j = N j from fun j hj =>
          Function.update_of_ne (fun (he : j = i) => hn (he ▸ hj)) ..)]
      ext
      simp
      tauto
    intro j hj
    rw [he,hz]
    rcases mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]
      obtain ⟨s,T,F,hs,hT,h,hp⟩ := hm'
      have hu := hN.recover hi'
      exact ⟨s,T,F,hs,hT,h.restrict hu,fun u h v h' => hp u (hu h) v (hu h')⟩
    rw [Function.update_of_ne (fun (he : j = i) => hn (he ▸ hj))]
    exact hN' _ hj

end
end Cascade.Failure
