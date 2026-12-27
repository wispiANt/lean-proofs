module

public import PachTardos.Definitions
public import LST.Reverse

@[expose] public section

/-! Unequal-radius extension of the seed argument in LST.Reverse.
We reuse the scalar shift, connectivity and block recovery lemmas. -/
namespace PT.Unshift
open Finset LST
variable {n k l t m a c : ℕ} {A B : PT.Family n} {I J X Y : Point n} {i j : Fin n}

lemma neighbor (hj : J.card + 1 ≤ k+l) (hl : l ≤ J.card)
    (hx : Seed J k X) (hy : Seed J k Y) (hd : (X \ Y).card ≤ 1) :
    ∃ Z, Seed J l Z ∧ X ∪ Z = J ∧ Y ∪ Z = J := by
  have hs : X ∩ Y ⊆ J := inter_subset_left.trans hx.1
  have hle : (J \ (X ∩ Y)).card ≤ l := by
    rw [card_sdiff_of_subset hs]
    have := card_sdiff_add_card_inter X Y
    rw [hx.2] at this
    omega
  obtain ⟨Z,hz,hsub,hcard⟩ := exists_subsuperset_card_eq sdiff_subset hle hl
  have he (W : Point n) (hw : W ⊆ J) (hh : X ∩ Y ⊆ W) : W ∪ Z = J := by
    refine Subset.antisymm (union_subset hw hsub) fun x h => ?_
    by_cases e : x ∈ W
    · exact mem_union_left _ e
    · exact mem_union_right _ (hz (mem_sdiff.mpr ⟨h,fun hi => e (hh hi)⟩))
  exact ⟨Z,⟨hsub,hcard⟩,he _ hx.1 inter_subset_left,he _ hy.1 inter_subset_right⟩

lemma agree (hi : i ∉ J) (hj : j ∉ J) (hne : i ≠ j)
    (h : Cross t A B) (hc : J.card + t = k+l+1)
    (hx : Seed J k X) (hy : Seed J l Y) (he : X ∪ Y = J)
    (ha : insert i X ∈ A) (hb : insert j Y ∈ B) : False := by
  have h1 := h _ ha _ hb
  have hiy : i ∉ Y := fun hh => hi (hy.1 hh)
  have hjx : j ∉ X := fun hh => hj (hx.1 hh)
  rw [insert_inter_of_notMem (by simp [hne,hiy]),inter_insert_of_notMem hjx] at h1
  have h2 := card_union_add_card_inter X Y
  rw [he,hx.2,hy.2] at h2
  omega

lemma force (hi : i ∉ J) (hj : j ∉ J) (hne : i ≠ j)
    (h : Cross t A B) (hc : J.card + t = k+l+1) (ht : 2 ≤ t) (hl : l ≤ J.card)
    (ca : ∀ X, Seed J k X → insert i X ∈ A ∨ insert j X ∈ A)
    (cb : ∀ Y, Seed J l Y → insert i Y ∈ B ∨ insert j Y ∈ B)
    (hx : Seed J k X) (hm : insert i X ∈ A) :
    (∀ Y, Seed J k Y → insert i Y ∈ A) ∧ (∀ Y, Seed J l Y → insert i Y ∈ B) := by
  have hc' : J.card + t = l+k+1 := by omega
  have all (Y) (hy : Seed J k Y) : insert i Y ∈ A := by
    refine seed_connected (fun Z => insert i Z ∈ A) ?_ hx hy hm
    intro U V hu hv hd hh
    obtain ⟨Z,hz,hu',hv'⟩ := neighbor (by omega) hl hu hv hd
    have hz' := (cb Z hz).resolve_right (agree hi hj hne h hc hu hz hu' hh)
    exact (ca V hv).resolve_right
      (agree hi hj hne h.symm hc' hz hv (by rwa [union_comm]) hz')
  refine ⟨all,fun Y hy => ?_⟩
  have hk : k ≤ J.card := hx.2 ▸ card_le_card hx.1
  obtain ⟨Z,hz,he,_⟩ := neighbor (by omega) hk hy hy (by simp)
  exact (cb Y hy).resolve_right (agree hi hj hne h hc hz hy (by rwa [union_comm]) (all _ hz))

lemma cut_block (hm : I.card = m) (ha : 2*a ≤ m) :
    cut I a = block (m-2*a) a I := by
  ext X
  simp only [cut,mem_filter,mem_univ,true_and,mem_block]
  have hh := card_sdiff_add_card_inter I X
  rw [inter_comm] at hh
  omega

lemma reverse (ht : 2 ≤ t) (hij : i < j) (ha : Increasing A) (hb : Increasing B)
    (h : Cross t A B) (hm : I.card = m) (he : m = t+a+c)
    (h1 : 2*a ≤ m) (h2 : 2*c ≤ m)
    (ea : shift i j A = cut I a) (eb : shift i j B = cut I c) :
    ∃ J, (J = I ∨ (i ∈ I ∧ j ∉ I ∧ J = insert j (I.erase i))) ∧
      A = cut J a ∧ B = cut J c := by
  rw [cut_block hm h1] at ea
  rw [cut_block hm h2] at eb
  by_cases e : i ∈ I ∧ j ∉ I
  · let J := I.erase i
    have hi : i ∉ J := notMem_erase _ _
    have hj : j ∉ J := by simp [J,e.2]
    have ei : insert i J = I := insert_erase e.1
    have hcard : J.card+1 = m := by rw [← ei,card_insert_of_notMem hi] at hm;exact hm
    rw [← ei] at ea eb
    let k := t+c-1
    let l := t+a-1
    have hk : k+1 = m-2*a+a := by unfold k;omega
    have hl : l+1 = m-2*c+c := by unfold l;omega
    have hc : J.card+t = k+l+1 := by omega
    have hle : l ≤ J.card := by omega
    obtain ⟨X,hx⟩ := seed_exists (show k ≤ J.card by omega)
    have ca := fun X (hx : Seed J k X) => seed_choice hi hj hx hk ea
    have cb := fun Y (hy : Seed J l Y) => seed_choice hi hj hy hl eb
    have finish (u : Fin n) (hu : u ∉ J) (hu' : u = i ∨ u = j)
        (ma : ∀ Y, Seed J k Y → insert u Y ∈ A)
        (mb : ∀ Y, Seed J l Y → insert u Y ∈ B) :
        (insert u J = I ∨ (i ∈ I ∧ j ∉ I ∧ insert u J = insert j (I.erase i))) ∧
          A = cut (insert u J) a ∧ B = cut (insert u J) c := by
      have hJ : (insert u J).card = m := by rw [card_insert_of_notMem hu,hcard]
      rw [cut_block hJ h1,cut_block hJ h2]
      refine ⟨?_,seed_block hi hj hu (by omega) hk ha ea ma,
        seed_block hi hj hu (by omega) hl hb eb mb⟩
      rcases hu' with rfl | rfl
      · exact Or.inl ei
      · exact Or.inr ⟨e.1,e.2,rfl⟩
    rcases ca X hx with hh | hh
    · obtain ⟨ma,mb⟩ := force hi hj hij.ne h hc ht hle ca cb hx hh
      exact ⟨_,finish i hi (.inl rfl) ma mb⟩
    · obtain ⟨ma,mb⟩ := force hj hi hij.ne' h hc ht hle
        (fun x hx => (ca x hx).symm) (fun y hy => (cb y hy).symm) hx hh
      exact ⟨_,finish j hj (.inr rfl) ma mb⟩
  · refine ⟨I,.inl rfl,?_⟩
    rw [cut_block hm h1,cut_block hm h2]
    exact ⟨shift_block_fixed (by omega) ea e,shift_block_fixed (by omega) eb e⟩
end PT.Unshift
