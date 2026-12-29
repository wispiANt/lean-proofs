module

public import GeneralPosition.Retain

@[expose] public section

open Finset Classical
namespace Cascade.Failure
noncomputable section
variable {d r k : ℕ} (f : Failure d r k) (J : Finset (Fin r))

theorem reserved_count {L : Family d r} {D : Finset (Point d)}
    (hd : D ⊆ f.pool) (hl : f.Lists J (f.ground J \ D) L) :
    (spare J (f.ground J \ D) L).card + (∑ i ∈ J, (f.rank i+1)) + D.card = f.U.ncard := by
  have he := hl.spare_card
  have hc := f.ground_size J
  have hu : D ⊆ f.ground J := hd.trans subset_union_left
  have := card_le_card hu
  rw [card_sdiff_of_subset hu] at he
  omega

theorem reserved_floor {D : Finset (Point d)} {c : ℕ}
    (hc : c ≤ d+1) (hr : ∀ i ∈ J, c ≤ f.rank i) :
    f.Floor J (f.ground J \ D) c :=
  fun _ h => f.ground_floor J hc hr _ (h.mono sdiff_subset)

theorem transfer {D : Finset (Point d)} (hd : D ⊆ f.pool)
    (P : Finset (Fin r)) (hp : ∀ i ∈ P, f.rank i ≤ 6)
    (hr : ∀ i ∈ J, 7 ≤ f.rank i) (i : Fin r) :
    f.support i ∩ f.strict J (f.ground J \ D) ⊆ f.joint P D i := by
  intro y hy
  obtain ⟨hy,hs⟩ := mem_inter.mp hy
  obtain ⟨hyg,L,hl⟩ := mem_filter.mp hs
  obtain ⟨B,hsub,hs⟩ := hl.endpoints
  have hb := hsub.mono (erase_subset _ _ |>.trans (sdiff_subset (s := f.ground J) (t := D)))
  let C := fun j => if j ∈ J then (B j : Set (Point d)) else f.A j
  have hp_1 : Packing f.X f.x C := by
    constructor
    · intro j
      by_cases h : j ∈ J
      · simpa [C,h] using coe_subset.mpr ((hb.sub j h).trans (f.ground_sub J))
      simpa [C,h] using f.pack.sub j
    · intro a b hn
      simp only [Function.onFun,C]
      by_cases ha : a ∈ J <;> by_cases hb' : b ∈ J
      · simpa [ha,hb'] using Finset.disjoint_coe.mpr (hb.sep ha hb' hn)
      · rw [ite_eq_left ha,ite_eq_right hb',← coe_support]
        exact disjoint_coe.mpr ((f.ground_out J hb').mono_left (hb.sub a ha))
      · rw [ite_eq_right ha,ite_eq_left hb',← coe_support]
        exact disjoint_coe.mpr ((f.ground_out J ha).mono_left (hb.sub b hb')).symm
      simpa [ha,hb',Function.onFun] using f.pack.disj hn
    intro j
    by_cases h : j ∈ J
    · simpa [C,h] using hs j h
    simpa [C,h] using f.pack.supp j
  refine mem_filter.mpr ⟨hy,C,hp_1,?_,?_,?_⟩
  · intro j hj
    have hn : j ∉ J := by
      intro h
      have := hr j h
      rcases hj with h|h
      · have := hp j h
        omega
      have := h.trans_le (min_le_left _ _)
      omega
    simp [C,hn]
  · intro u hu j
    by_cases h : j ∈ J
    · simp only [C,ite_eq_left h,mem_coe]
      exact fun h' => (mem_sdiff.mp (mem_erase.mp (hsub.sub j h h')).2).2 hu
    simpa [C,h] using f.pool_free (hd hu) j
  intro j
  by_cases h : j ∈ J
  · simp only [C,ite_eq_left h,mem_coe]
    exact fun h' => (mem_erase.mp (hsub.sub j h h')).1 rfl
  simp only [C,ite_eq_right h,← coe_support,mem_coe]
  exact disjoint_left.mp (f.ground_out J h) (mem_sdiff.mp hyg).1

end
end Cascade.Failure
