module

public import CrossUniform.Basic

@[expose] public section

open Finset
namespace CrossUniform
variable {n k t j : ℕ} {S B : Finset (Fin n)}

/-- Extend a partial witness by choosing new points outside B. -/
theorem extend_avoiding {X : Finset (Fin n)}
    (hx : X.card ≤ k) (h : k ≤ (X ∪ (univ \ B)).card) :
    ∃ Y : Finset (Fin n), X ⊆ Y ∧ Y.card = k ∧ Y ∩ B = X ∩ B := by
  obtain ⟨Y,hxy,hy,he⟩ := exists_subsuperset_card_eq
    (show X ⊆ X ∪ (univ \ B) from subset_union_left) hx h
  refine ⟨Y,hxy,he,Subset.antisymm ?_ (inter_subset_inter hxy Subset.rfl)⟩
  intro x hx'
  obtain ⟨hY,hB⟩ := mem_inter.mp hx'
  exact mem_inter.mpr ⟨(mem_union.mp (hy hY)).resolve_right
    (fun hh => (mem_sdiff.mp hh).2 hB), hB⟩

/-- A nonmember B admits a deficient partner in the model. Select j+1
points in S outside B first, then extend to t+j points in S. -/
theorem deficient (ht : 1 ≤ t) (hj : j ≤ k-t) (htk : t ≤ k)
    (hn : 2*k < n+t) (hs : S.card = t+2*j) (hb : B.card = k)
    (hbad : (B ∩ S).card < t+j) :
    ∃ F ∈ model k t j S, (F ∩ B).card < t := by
  have h1 : j+1 ≤ (S \ B).card := by rw [card_sdiff]; omega
  obtain ⟨Z,hz,hzc⟩ := exists_subset_card_eq h1
  have hzs : Z ⊆ S := fun _ h => (mem_sdiff.mp (hz h)).1
  obtain ⟨X,hzx,hxs,hx⟩ := exists_subsuperset_card_eq hzs
    (show Z.card ≤ t+j by omega) (by omega)
  have hl : Z ⊆ X \ B := fun _ h =>
    mem_sdiff.mpr ⟨hzx h,(mem_sdiff.mp (hz h)).2⟩
  have hsmall : (X ∩ B).card < t := by
    have hc := card_le_card hl
    rw [card_sdiff, inter_comm B X] at hc
    omega
  let U := X ∪ (univ \ B)
  by_cases hu : k ≤ U.card
  · obtain ⟨F,hf,hfc,hfb⟩ := extend_avoiding (show X.card ≤ k by omega) hu
    exact ⟨F,mem_filter.mpr ⟨mem_layer.mpr hfc,hx ▸ card_le_card (subset_inter hf hxs)⟩,
      by rwa [hfb]⟩
  · obtain ⟨F,hf,_,hfc⟩ := exists_subsuperset_card_eq (subset_univ U)
      (show U.card ≤ k by omega) (by simp; omega)
    have hf' : X ⊆ F := Subset.trans subset_union_left hf
    have hc : (univ \ B).card ≤ (F \ B).card := by
      apply card_le_card
      exact fun x h => mem_sdiff.mpr ⟨hf (mem_union_right _ h),(mem_sdiff.mp h).2⟩
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_sdiff, inter_comm B F] at hc
    exact ⟨F,mem_filter.mpr ⟨mem_layer.mpr hfc,hx ▸ card_le_card (subset_inter hf' hxs)⟩,
      by omega⟩

theorem partner_forced {D : Family n} (ht : 1 ≤ t) (hj : j ≤ k-t) (htk : t ≤ k)
    (hn : 2*k < n+t) (hs : S.card = t+2*j) (hc : admissible k t (model k t j S) D)
    (he : D.card = (model k t j S).card) : D = model k t j S := by
  apply eq_of_subset_of_card_le _ he.ge
  intro F hf
  refine mem_filter.mpr ⟨hc.2.1 hf, ?_⟩
  by_contra! hbad
  obtain ⟨G,hg,hlt⟩ := deficient ht hj htk hn hs (mem_layer.mp (hc.2.1 hf)) hbad
  exact hlt.not_ge (hc.2.2 G hg F hf)

end CrossUniform
