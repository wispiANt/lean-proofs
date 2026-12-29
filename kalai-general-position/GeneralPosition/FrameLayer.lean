module

public import GeneralPosition.Hop

@[expose] public section

open Finset Classical
namespace Cascade.Failure
noncomputable section
variable {d r k c n : ℕ} {f : Failure d r k} {J I : Finset (Fin r)}
    {Y Z : Finset (Point d)} {L M : Family d r}

structure Cut (f : Failure d r k) (J : Finset (Fin r)) (Y : Finset (Point d))
    (I : Finset (Fin r)) (Z : Finset (Point d)) (c : ℕ) : Prop where
  sub : I ⊆ J
  small : Z ⊆ Y
  floor : f.Floor (J \ I) Z c
  extend : ∀ N, f.Lists (J \ I) Z N → ∃ M, f.Lists J Y M ∧
    (∀ j ∈ J \ I, M j = N j) ∧ (spare (J \ I) Z N ⊆ spare J Y M) ∧
    (∀ i ∈ I, Disjoint (M i) Z ∧ Port f.X f.x c (M i) (f.strict (J \ I) Z))

theorem Lists.rest_floor (h : f.Lists J Y L) (hi : I ⊆ J) (hf : f.Floor J Y c) :
    f.Floor (J \ I) (spare I Y L) c := by
  induction I using Finset.induction_on generalizing J Y with
  | empty => simpa [spare] using hf
  | @insert i I hn ih =>
    obtain ⟨hi,hh⟩ := insert_subset_iff.mp hi
    obtain ⟨S,hs⟩ := h.edge i hi
    have he : J \ insert i I = J.erase i \ I := by ext; simp; tauto
    have hz : spare (insert i I) Y L = spare I (Y \ L i) L := by
      unfold spare
      rw [biUnion_insert]
      ext
      simp
      tauto
    rw [he,hz]
    exact ih (h.remove hi) (fun j hj =>
      mem_erase.mpr ⟨fun he => hn (he ▸ hj),hh hj⟩) (hf.remove (h.sub i hi) hs Subset.rfl)

theorem Lists.cut (h : f.Lists J Y L) (hg : Y ⊆ f.X) (hf : f.Floor J Y c) (hn : n ≤ J.card) :
    ∃ I : Finset (Fin r), ∃ Z N, I.card = n ∧ f.Cut J Y I Z c ∧ f.Lists (J \ I) Z N ∧
      (spare (J \ I) Z N).card = (spare J Y L).card := by
  obtain ⟨I,hi,hI⟩ := exists_subset_card_eq hn
  obtain ⟨M,hm,hh⟩ := h.front hi hg hf
  let Z := spare I Y M
  have hZ : Z ⊆ Y := sdiff_subset
  have hrest := hm.rest hi
  refine ⟨I,Z,M,hI,⟨hi,hZ,hm.rest_floor hi hf,?_⟩,hrest,?_⟩
  · intro N hN
    let A := fun i => if i ∈ I then M i else N i
    have hmn : f.Lists I (I.biUnion M) M :=
      ⟨⟨fun i h => subset_biUnion_of_mem M h,(hm.shrink hi).sep⟩,(hm.shrink hi).edge⟩
    have hd : Disjoint (I.biUnion M) Z := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    have hj := hmn.merge hN (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha) hd
    have hs : I.biUnion M ⊆ Y := biUnion_subset.mpr (hm.shrink hi).sub
    rw [union_sdiff_of_subset hi] at hj
    refine ⟨A,⟨hj.toWithin.mono (union_subset hs hZ),hj.edge⟩,
      fun j h => ite_eq_right (mem_sdiff.mp h).2,?_,?_⟩
    · intro y hy
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨hZ hy,?_⟩
      intro h
      obtain ⟨j,hj,hA⟩ := mem_biUnion.mp h
      by_cases hji : j ∈ I
      · rw [show A j = M j from ite_eq_left hji] at hA
        exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨j,hji,hA⟩)
      rw [show A j = N j from ite_eq_right hji] at hA
      exact hn (mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hj,hji⟩,hA⟩)
    intro i hii
    rw [show A i = M i from ite_eq_left hii]
    exact ⟨hd.mono_left (subset_biUnion_of_mem _ hii),hh _ hii⟩
  have hz : Z.card+I.card*(d+2) = Y.card := (hm.shrink hi).spare_card
  have hj := hrest.spare_card
  have he := h.spare_card
  have hcard : (J \ I).card*(d+2)+I.card*(d+2) = J.card*(d+2) := by
    rw [← add_mul,card_sdiff_of_subset hi,Nat.sub_add_cancel (card_le_card hi)]
  unfold Z at *
  omega

end
end Cascade.Failure
