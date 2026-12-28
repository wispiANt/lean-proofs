module

public import Joined.Tree.DeletedNestedSlices
public import Joined.Window.Defs

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- Complete a retained subset by replacing deleted labels with
larger surviving labels. Every replacement is a right shift, so
a rejected completed row forces rejection in the original row. -/
theorem deleted_shift_transport {α : Type*} [LinearOrder α] [DecidableEq α] (A D X Y : Finset α)
    (hAD : Disjoint A D) (hX : X ⊆ A∪D) (hY : Y ⊆ A) (hkeep : X∩A ⊆ Y)
    (hcard : X.card = Y.card) (hsep : ∀ x ∈ D, ∀ y ∈ A, x < y)
    (pass : Finset α → Prop)
    (hshift : ∀ T ⊆ A∪D, ∀ x ∈ T, ∀ y ∈ (A∪D) \ T, x < y → pass T →
      pass (insert y (T.erase x))) :
    pass X → pass Y := by
  intro hp
  let K := X∩A
  let E := X \ K
  let F := Y \ K
  have hKX : K ⊆ X := inter_subset_left
  have hKY : K ⊆ Y := hkeep
  have hEY : E ⊆ D := by
    intro x hx
    have hh := mem_sdiff.mp hx
    exact (mem_union.mp (hX hh.1)).resolve_left (fun hA => hh.2 (mem_inter.mpr ⟨hh.1,hA⟩))
  have hFA : F ⊆ A := sdiff_subset.trans hY
  have he : E.card = F.card := by rw [card_sdiff_of_subset hKX,card_sdiff_of_subset hKY,hcard]
  have hu : K∪E = X := union_sdiff_of_subset hKX
  have hv : K∪F = Y := union_sdiff_of_subset hKY
  rw [← hu] at hp
  rw [← hv]
  have H (E F K : Finset α) (heD : E ⊆ D) (hfA : F ⊆ A) (hKA : K ⊆ A)
      (hdKF : Disjoint K F) (he : E.card = F.card) (hp : pass (K∪E)) : pass (K∪F) := by
    induction E using Finset.strongInduction generalizing F K with
    | H E ih =>
      by_cases hE : E.Nonempty
      · obtain ⟨x,hx⟩ := hE
        have hF : F.Nonempty := card_pos.mp (he ▸ card_pos.mpr ⟨x,hx⟩)
        obtain ⟨y,hy⟩ := hF
        have hxD := heD hx
        have hyA := hfA hy
        have hxK : x ∉ K := fun hm => disjoint_left.mp hAD (hKA hm) hxD
        have hyK : y ∉ K := disjoint_right.mp hdKF hy
        have hyE : y ∉ E := fun hm => disjoint_left.mp hAD hyA (heD hm)
        have hs : K∪E ⊆ A∪D := union_subset_union hKA heD
        have hnew := hshift _ hs x (mem_union_right _ hx) y
          (mem_sdiff.mpr ⟨mem_union_left _ hyA,by simp [hyK,hyE]⟩) (hsep x hxD y hyA) hp
        have hstep : insert y ((K∪E).erase x) = insert y K ∪ E.erase x := by
          ext v
          simp only [mem_insert,mem_erase,mem_union]
          by_cases hv : v = x
          · subst v
            simp [hxK]
          · tauto
        rw [hstep] at hnew
        have hdf : Disjoint (insert y K) (F.erase y) := by
          refine disjoint_left.mpr fun z hz hf => ?_
          rcases mem_insert.mp hz with he | hm
          · subst z
            exact notMem_erase _ _ hf
          · exact disjoint_left.mp hdKF hm (mem_of_mem_erase hf)
        have h := ih (E.erase x) (erase_ssubset hx) (F.erase y) (insert y K)
          ((erase_subset ..).trans heD) ((erase_subset ..).trans hfA) (insert_subset hyA hKA)
          hdf (by rw [card_erase_of_mem hx,card_erase_of_mem hy,he]) hnew
        have hjoin : insert y K ∪ F.erase y = K∪F := by
          rw [insert_union,← union_insert,insert_erase hy]
        rwa [hjoin] at h
      · have hE' : E = ∅ := not_nonempty_iff_eq_empty.mp hE
        have hF' : F = ∅ := card_eq_zero.mp (he.symm.trans (by simp [hE']))
        simpa only [hE',hF',union_empty] using hp
  exact H E F K hEY hFA inter_subset_right disjoint_sdiff he hp

end WindowTree
