module

public import PachTardos.Short

@[expose] public section

namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [DecidableEq α] {C J T : Finset α} {i b : α}
  {K : ℤ} {f : Face α} {w : α → ℝ} {A D : Finset (Finset α)}
  {B r W : ℕ}

lemma admissible_iff (hr : (r:ℤ) = K + T.card) :
    admissible r A D ↔ budget K T A D := by
  unfold admissible budget
  simp only [← hr,Int.ofNat_le]

lemma opt_of_best (hr : (r:ℤ) = K + T.card) (ho : Rank.best w (C ∪ T) r A D) :
    optimum w C T K A D :=
  fun _ _ ha hd ht => ho _ _ ha hd ((admissible_iff hr).mpr ht)

lemma RankBest_symm (ho : Rank.best w T r A D) : Rank.best w T r D A := by
  intro X Y hx hy ht
  rw [mul_comm,mul_comm (weight w D)]
  exact ho _ _ hy hx (fun E he F hf => by rw [union_comm]; exact ht F hf E he)

lemma outer_price
    (h : Disjoint C (insert i J)) (hi : i ∉ J) (hK : 0 ≤ K) (hk : K < C.card)
    (hr : (r:ℤ) = K + (insert i J).card)
    (hw : ∀ x ∈ C ∪ insert i J, 1 ≤ w x)
    (ha : A = rowL C (insert i J) f) (hd : D = rowR C (insert i J) K f)
    (hg : Good J K C.card f (fun Z => f (insert i Z)))
    (hs : Shift J f (fun Z => f (insert i Z)))
    (hda : downset A) (hdd : downset D) (ht : admissible r A D)
    (ho : Rank.best w (C ∪ insert i J) r A D)
    (hp : 0 < weight w A) (hq : 0 < weight w D) (hx : active i A) (hy : active i D)
    (hn : ¬(symmetric (insert i C) J A ∧ symmetric (insert i C) J D)) :
    ∃ u v : ℕ, u ≤ v ∧ v < C.card ∧ (u:ℤ)+v = K ∧
      (ratio w C u - 1) * ratio w C v < w i*(w i+1) := by
  have hc : i ∉ C := fun he => disjoint_left.mp h he (mem_insert_self _ _)
  have hi' : i ∉ C ∪ J := by simp [hi,hc]
  have hwi := hw i (mem_union_right _ (mem_insert_self _ _))
  have hj : ∀ x ∈ J, 1 ≤ w x := fun x he => hw x (mem_union_right _ (mem_insert_of_mem he))
  have hmax := opt_of_best hr ho
  rw [union_insert] at ho hw
  have hwa : ∀ x ∈ C ∪ J, 1 ≤ w x := fun x he => hw x (mem_insert_of_mem he)
  have hsub : A ⊆ (insert i (C ∪ J)).powerset := by
    rw [← union_insert,ha]; exact filter_subset _ _
  have hsub' : D ⊆ (insert i (C ∪ J)).powerset := by
    rw [← union_insert,hd]; exact filter_subset _ _
  have hl := active_mass hi' hwa (zero_le_one.trans hwi) hsub hsub' hda hdd ht ho hx hq
  have ht' : admissible r D A := fun E he F hf => by rw [union_comm]; exact ht F hf E he
  have hl' := active_mass hi' hwa (zero_le_one.trans hwi) hsub' hsub hdd hda ht'
    (RankBest_symm ho) hy hp
  subst A D
  obtain ⟨k,hk1,hk2,hflat⟩ := interior_flat hc hg hk hn
  refine price hg hs (face_maximal h hi f hmax) hk1 hk2
    (fun x he => hwa x (mem_union_left _ he))
    (fun Z _ => wt_pos hj sdiff_subset)
    (fun Z hz => wt_pos hj hz) hflat hK hwi ?_ ?_ (active_edge hc hi hx) ?_ ?_
  · rw [← faceL h hi f]; exact hp
  · rw [← faceR h hi f]; exact hq
  · rw [absent_left h hi,← faceL h hi f]; exact hl
  · rw [absent_right (f := f) (K := K) h hi,← faceR h hi f]; exact hl'

lemma last_test (h : Disjoint C T) (hb : b ∈ T)
    (hB : 2 ≤ B) (he : w b = B) (hr : (r:ℤ) = K + T.card)
    (hw : ∀ x ∈ C ∪ T, 1 ≤ w x) (hw' : ∀ x ∈ C ∪ T, w x ≤ B)
    (hW : (∑ x ∈ C, w x) = W) (hlen : 3 ≤ T.card)
    (hda : downset A) (hdd : downset D) (ht : admissible r A D)
    (ha : A ⊆ (C ∪ T).powerset) (hd : D ⊆ (C ∪ T).powerset)
    (ho : Rank.best w (C ∪ T) r A D)
    (hp : 0 < weight w A) (hq : 0 < weight w D) (hx : active b A)
    (hsa : ∀ E ∈ A, ∀ x ∈ E, b ∉ E → insert b (E.erase x) ∈ A)
    (hsd : ∀ E ∈ D, ∀ x ∈ E, b ∉ E → insert b (E.erase x) ∈ D)
    (hi : i ∈ T) (hprice : ∃ u v : ℕ, u ≤ v ∧ v < C.card ∧ (u:ℤ)+v = K ∧
      (ratio w C u - 1) * ratio w C v < w i*(w i+1)) : False := by
  let I := C ∪ T.erase b
  have hi' : i ∈ C ∪ T := mem_union_right _ hi
  have hbi : b ∉ I := by simp [I,show b ∉ C from fun hc => disjoint_left.mp h hc hb]
  have hiI : I ⊆ C ∪ T := union_subset_union (Subset.refl _) (erase_subset _ _)
  have heq : C ∪ T = insert b I := by unfold I; rw [← union_insert,insert_erase hb]
  have hcore : I \ T.erase b = C := by
    ext x
    have hh : x ∈ C → x ∉ T := fun hc => disjoint_left.mp h hc
    simp only [I,mem_sdiff,mem_union,mem_erase]
    tauto
  rw [heq] at ha hd ho
  have hpair := split_pair ha hd hda hdd ht
  have hbest := split_best hbi ho
  rw [split_weight w b A] at hp
  rw [split_weight w b D] at hq
  rw [he] at hp hq hbest
  obtain ⟨u,v,huv,hv,hk,hpr⟩ := hprice
  have hct := card_erase_of_mem hb
  refine no_priced_segment (I := I) (J := T.erase b) (W := W) (u := u) (v := v)
    (hw _ hi') (hw' _ hi') hB (fun x hx => hw x (hiI hx)) (fun x hx => hw' x (hiI hx))
    (fun _ he => mem_union_right _ he) (by omega) (by omega) huv ?_ ?_ ?_
    hpair hbest (plus_below hsa hda) (plus_below hsd hdd) hp hq hx
  · rw [hcore]; exact hv.le
  · rwa [hcore]
  · rwa [hcore]
end PT.Height

namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [DecidableEq α] {C J : Finset α} {i b : α}
  {K : ℤ} {w : α → ℝ} {A D : Finset (Finset α)}
  {B r W : ℕ}

lemma terminal_bound (hb : b ∈ J)
    (hw : ∀ x ∈ C ∪ insert i J, 1 ≤ w x)
    (hda : downset A) (hdd : downset D) (ht : admissible r A D)
    (ha : A ⊆ (C ∪ insert i J).powerset) (hd : D ⊆ (C ∪ insert i J).powerset)
    (ho : Rank.best w (C ∪ insert i J) r A D)
    (hq : 0 < weight w D) (hx : active b A) :
    w b ^ 2 * weight w (minus b A) ≤ weight w (plus b A) := by
  have hb' : b ∈ C ∪ insert i J := mem_union_right _ (mem_insert_of_mem hb)
  let I := (C ∪ insert i J).erase b
  have heq : C ∪ insert i J = insert b I := (insert_erase hb').symm
  rw [heq] at ha hd ho
  rw [split_weight w b D] at hq
  exact active_bound (I := I) (fun _ hh => hw _ (mem_of_mem_erase hh)) (zero_le_one.trans (hw _ hb'))
    (split_pair ha hd hda hdd ht) (split_best (notMem_erase _ _) ho) hx hq

/-- Once the tail has an integral last weight at least two, a symmetric
core of size at least t extends to the first tail point. -/
theorem extend_core (h : Disjoint C (insert i J)) (hi : i ∉ J)
    (hK : 0 ≤ K) (hk : K < C.card) (hr : (r:ℤ) = K + (insert i J).card)
    (hw : ∀ x ∈ C ∪ insert i J, 1 ≤ w x)
    (hW : (∑ x ∈ C, w x) = W)
    (ha : A ⊆ (C ∪ insert i J).powerset) (hd : D ⊆ (C ∪ insert i J).powerset)
    (hs : symmetric C (insert i J) A) (ht : admissible r A D)
    (hm : maximal C (insert i J) K A D) (hmove : moves C (insert i J) A)
    (hsh : tailShift J i (D.image (right C (insert i J))))
    (hda : downset A) (hdd : downset D)
    (ho : Rank.best w (C ∪ insert i J) r A D)
    (hp : 0 < weight w A) (hq : 0 < weight w D) (hx : active i A) (hy : active i D)
    (hbinfo : J.Nonempty → ∃ b ∈ J, ∃ B : ℕ, 2 ≤ B ∧ w b = B ∧
      (∀ x ∈ C ∪ insert i J, w x ≤ B) ∧ active b A ∧ active b D ∧
      (∀ E ∈ A, ∀ x ∈ E, b ∉ E → insert b (E.erase x) ∈ A) ∧
      (∀ E ∈ D, ∀ x ∈ E, b ∉ E → insert b (E.erase x) ∈ D)) :
    symmetric (insert i C) J A ∧ symmetric (insert i C) J D := by
  let f := envelope (D.image (right C (insert i J))) K C.card
  have hrep : A = rowL C (insert i J) f ∧ D = rowR C (insert i J) K f :=
    family_representation h ha hd hs ((admissible_iff hr).mp ht) hm hk hmove
  have hg : Good J K C.card f (fun Z => f (insert i Z)) :=
    good_envelope encodeR_valid hk.le (by omega)
  have hf : Shift J f (fun Z => f (insert i Z)) := shifted_envelope hi hsh
  by_contra hn
  have hno := hn
  rw [hrep.1,hrep.2] at hno
  have hci : i ∉ C := fun hc => disjoint_left.mp h hc (mem_insert_self _ _)
  obtain ⟨k,_,_,hflat⟩ := interior_flat hci hg hk hno
  have hne : J.Nonempty := by
    by_contra hh
    have hj := not_nonempty_iff_eq_empty.mp hh
    have hact := hx
    rw [hrep.1] at hact
    obtain ⟨X,hX,hX'⟩ := active_edge hci hi hact
    obtain ⟨Y,hY,h1,h2⟩ := hflat
    have he : X = Y := Subset.antisymm (hX.trans (hj.symm ▸ empty_subset Y)) (hY.trans (hj.symm ▸ empty_subset X))
    subst Y
    exact hX' (h1.trans h2.symm)
  obtain ⟨b,hb,B,hB,he,hw',hba,hbd,hsa,hsd⟩ := hbinfo hne
  rcases lt_or_ge J.card 2 with hshort | hlong
  · have hj : J = {b} := eq_singleton_iff_unique_mem.mpr ⟨hb,fun x hx' => by
      by_contra hn'
      exact (not_lt_of_ge (Nat.le_of_lt_succ hshort)) (one_lt_card.mpr ⟨x,hx',b,hb,hn'⟩)⟩
    have ht' : admissible r D A := fun E he F hf => by rw [union_comm]; exact ht F hf E he
    have h1 := terminal_bound hb hw hda hdd ht ha hd ho hq hba
    have h2 := terminal_bound hb hw hdd hda ht' hd ha (RankBest_symm ho) hp hbd
    have hac := hw i (mem_union_right _ (mem_insert_self _ _))
    have hab := (hw' i (mem_union_right _ (mem_insert_self _ _))).trans he.ge
    have hcb : b ∉ C := fun hc => disjoint_left.mp h hc (mem_insert_of_mem hb)
    rw [hrep.1] at hp h1
    rw [hrep.2] at hq h2
    subst J
    exact two_tail hcb hci (fun e => hi (e ▸ hb)) (fun _ hh => hw _ (mem_union_left _ hh))
      hac hab (by rw [he]; exact_mod_cast hB) hg hf hflat hp hq h1 h2
  have hprice := outer_price h hi hK hk hr hw hrep.1 hrep.2 hg hf hda hdd ht ho hp hq hx hy hn
  exact last_test h (mem_insert_of_mem hb) hB he hr hw hw' hW
    (by rw [card_insert_of_notMem hi];omega) hda hdd ht ha hd ho hp hq hba hsa hsd
    (mem_insert_self _ _) hprice
end PT.Height
