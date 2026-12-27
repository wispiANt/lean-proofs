module

public import PachTardos.FaceActivity

@[expose] public section

namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [DecidableEq α] {C J E : Finset α} {i : α} {f : Face α} {K : ℤ}

lemma shifted_card (hc : i ∉ C) (E : Finset α) :
    (insert i C ∩ E).card = (C ∩ E).card + if i ∈ E then 1 else 0 := by
  split
  · next h =>
    have he : insert i C ∩ E = insert i (C ∩ E) := by
      ext x
      by_cases hx : x = i <;> simp [hx,h]
    rw [he,card_insert_of_notMem (by simp [hc])]
  · next h =>
    have he : insert i C ∩ E = C ∩ E := by
      ext x
      by_cases hx : x = i <;> simp [hx,h]
    rw [he,add_zero]

lemma no_flat (hg : Good J K C.card f (fun Z => f (insert i Z))) (hK : K < C.card)
    (hn : ¬∃ k, K-C.card < k ∧ k < C.card ∧ ∃ Z ⊆ J, flat f (fun Z => f (insert i Z)) k Z)
    {Z} (hz : Z ⊆ J) :
    f (insert i Z) = f Z+1 ∨
    (f (insert i Z) = f Z ∧ (f Z < 0 ∧ f Z = K-C.card ∨ f Z = C.card)) := by
  have h := hg.edge Z hz
  have h' := hg.bounds Z hz
  have hne : ¬(K-C.card < f Z ∧ f Z < C.card ∧ f (insert i Z) = f Z) :=
    fun hh => hn ⟨_,hh.1,hh.2.1,Z,hz,rfl,hh.2.2⟩
  omega

theorem interior_flat (hc : i ∉ C)
    (hg : Good J K C.card f (fun Z => f (insert i Z))) (hK : K < C.card)
    (hn : ¬(symmetric (insert i C) J (rowL C (insert i J) f) ∧
           symmetric (insert i C) J (rowR C (insert i J) K f))) :
    ∃ k, K-C.card < k ∧ k < C.card ∧ ∃ Z ⊆ J, flat f (fun Z => f (insert i Z)) k Z := by
  by_contra h
  have aux (E : Finset α) : (C ∩ E).card ≤ C.card := card_le_card inter_subset_left
  have hL (E : Finset α) : insert i J \ E =
      if i ∈ E then J \ E else insert i (J \ E) := by
    ext x
    by_cases hx : x = i <;> by_cases hi : i ∈ E <;> simp [hx,hi]
  have hR (E : Finset α) : insert i J ∩ E =
      if i ∈ E then insert i (J ∩ E) else J ∩ E := by
    ext x
    by_cases hx : x = i <;> by_cases hi : i ∈ E <;> simp [hx,hi]
  have hs (F : Finset α) (hs : F ⊆ insert i C ∪ J) : F ⊆ C ∪ insert i J := by
    rwa [union_insert,← insert_union]
  apply hn
  constructor
  · intro E he F hf hh
    obtain ⟨_,he'⟩ := rowL_iff.mp he
    obtain ⟨h1,h2⟩ := Prod.mk.inj hh
    change J \ F = J \ E at h1
    change (insert i C ∩ F).card = (insert i C ∩ E).card at h2
    rw [shifted_card hc,shifted_card hc] at h2
    refine rowL_iff.mpr ⟨hs _ hf,?_⟩
    have h3 := no_flat hg hK h (show J \ E ⊆ J from sdiff_subset)
    have := aux F
    rw [hL] at he'
    rw [hL,h1]
    by_cases hE : i ∈ E <;> by_cases hF : i ∈ F <;>
      simp only [hE,hF,if_true,if_false] at he' h2 ⊢ <;> omega
  · intro E he F hf hh
    obtain ⟨_,he'⟩ := rowR_iff.mp he
    obtain ⟨h1,h2⟩ := Prod.mk.inj hh
    change J \ F = J \ E at h1
    have h1' : J ∩ F = J ∩ E := by
      ext x
      have hh := Finset.ext_iff.mp h1 x
      simp only [mem_sdiff,mem_inter] at *
      tauto
    change (insert i C ∩ F).card = (insert i C ∩ E).card at h2
    rw [shifted_card hc,shifted_card hc] at h2
    refine rowR_iff.mpr ⟨hs _ hf,?_⟩
    have h3 := no_flat hg hK h (show J ∩ E ⊆ J from inter_subset_left)
    have := aux F
    rw [hR] at he'
    rw [hR,h1']
    by_cases hE : i ∈ E <;> by_cases hF : i ∈ F <;>
      simp only [hE,hF,if_true,if_false] at he' h2 ⊢ <;> omega

lemma active_edge (hc : i ∉ C) (hi : i ∉ J) (ha : active i (rowL C (insert i J) f)) :
    ∃ Z ⊆ J, f Z ≠ f (insert i Z) := by
  obtain ⟨E,he⟩ := ha
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  obtain ⟨he,hne⟩ := mem_filter.mp he
  obtain ⟨hs,hf⟩ := rowL_iff.mp he
  rw [minus_left hc hi] at hn
  refine ⟨J \ E,sdiff_subset,fun h => hn (rowL_iff.mpr ⟨?_,?_⟩)⟩
  · rw [union_insert] at hs
    exact fun x hx => (mem_insert.mp (hs hx)).resolve_left (fun e => hne (e ▸ hx))
  · have heq : insert i J \ E = insert i (J \ E) := by
      ext x
      by_cases hx : x = i <;> simp [hx,hne]
    rwa [h,← heq]
end PT.Height
