module

public import OrdinaryDiversity.Triple

@[expose] public section

open Finset
namespace FranklWang
variable {n k t : ℕ} {F : Family n}

/-- Complement relative to the deletion, retaining the ambient Fin n
so that no change of ground type is necessary for Kruskal–Katona. -/
theorem large_up (hf : uniform F k) (hk : 2 ≤ k) (ht : k ≤ t) (hn : t ≤ n-1)
    (hl : large F k) (hn' : 3 ≤ n) : large (up F t) t := by
  intro i
  let U := (univ : Finset (Fin n)).erase i
  have hu : #U = n-1 := by simp [U]
  have sub : ∀ A ∈ avoiding F i, A ⊆ U := by
    intro A h x hx
    exact mem_erase.mpr ⟨by rintro rfl; exact (mem_filter.mp h).2 hx,mem_univ _⟩
  let C := (avoiding F i).image (fun A => U \ A)
  have size : Set.Sized (n-1-k) (C : Set (Finset (Fin n))) := by
    intro B h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    rw [card_sdiff_of_subset (sub A ha),hu,hf A (mem_filter.mp ha).1]
  have sym (r : ℕ) (hr : 2 ≤ r) (hs : r ≤ n-1) :
      (n-3).choose (n-1-r) = bound n r := by
    rw [show n-1-r = n-3-(r-2) by omega,Nat.choose_symm (by omega)]
    rfl
  have init : (n-3).choose (n-1-k) ≤ #C := by
    rw [sym k hk (by omega)]
    unfold C
    rw [card_image_of_injOn]
    · exact hl i
    intro A h B g e
    simpa only [Finset.sdiff_sdiff_eq_self (sub A h),Finset.sdiff_sdiff_eq_self (sub B g)] using
      congrArg (fun X => U \ X) e
  have kk := kruskal_katona_lovasz_form (i := t-k) (by omega) (by omega) (by omega) size init
  rw [show n-1-k-(t-k) = n-1-t by omega,sym t (by omega) hn] at kk
  apply kk.trans
  refine le_trans (card_le_card ?_) (card_image_le (s := avoiding (up F t) i)
    (f := fun A => U \ A))
  intro B h
  obtain ⟨D,hd,hb,he⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp h
  have hc : #D = n-1-k := size hd
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hd
  have hs : B ⊆ U := hb.trans sdiff_subset
  refine mem_image.mpr ⟨U \ B,mem_filter.mpr ⟨?_,?_⟩,Finset.sdiff_sdiff_eq_self hs⟩
  · apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, A, (mem_filter.mp ha).1, ?_⟩
    · rw [card_sdiff_of_subset hs,hu]
      omega
    · intro x hx
      exact mem_sdiff.mpr ⟨sub A ha hx,fun g => (mem_sdiff.mp (hb g)).2 hx⟩
  · exact fun g => notMem_erase i univ (mem_sdiff.mp g).1

def intersecting (F : Family n) :=
  ∀ A ∈ F, ∀ B ∈ F, ∃ x ∈ A, x ∈ B

theorem up_intersecting (hf : intersecting F) : intersecting (up F t) := by
  intro A h B g
  obtain ⟨_,_,X,hx,hs⟩ := mem_filter.mp h
  obtain ⟨_,_,Y,hy,ht⟩ := mem_filter.mp g
  obtain ⟨x,ha,hb⟩ := hf X hx Y hy
  exact ⟨x,hs ha,ht hb⟩

theorem up_uniform : uniform (up F t) t :=
  fun _ h => (mem_filter.mp h).2.1

end FranklWang
