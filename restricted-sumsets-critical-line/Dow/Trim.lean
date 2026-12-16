module

public import Dow.ColorSmooth

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! Quantitative trimming. An error set with a long empty window and
small translation loss has few errors in every window of that length.
This supplies the overlap bound directly, without choosing first errors. -/

open Finset
namespace Dow.Trim

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {s : ℕ}

lemma variation (H : Finset (ZMod p)) (ht : t ≠ 0) (x y : ZMod p) :
    winCount H t s x ≤ winCount H t s y + loss H (s • t) := by
  let T := Ico (winCount H t s y) (winCount H t s x)
  have hs := winCount_compl H t s x
  have hsub : T ⊆ range s := fun i hi => mem_range.mpr (by
    have := (mem_Ico.mp hi).2; omega)
  have hpos (i : ℕ) (hi : i ∈ T) : 1 ≤ loss (superLevel H t s i) t := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    apply prime_loss_pos _ _ _ ht
    · exact ⟨x,mem_superLevel.mpr hb⟩
    · have hnu : y ∉ superLevel H t s i := fun h' => by have := mem_superLevel.mp h'; omega
      simpa [ZMod.card] using card_lt_card (ssubset_iff_of_subset (subset_univ _)
        |>.mpr ⟨y, mem_univ _, hnu⟩)
  have hh := (sum_le_sum hpos).trans ((sum_le_sum_of_subset hsub).trans
    (superLevel_variation H t s))
  simp only [sum_const, smul_eq_mul, mul_one, T, Nat.card_Ico] at hh
  omega

lemma win_card (H : Finset (ZMod p)) (ht : t ≠ 0) (x : ZMod p) (hs : s ≤ p) :
    winCount H t s x = #(H ∩ arc x t s) := by
  unfold winCount
  apply card_bij (fun i _ => x+i • t)
  · intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨h,mem_arc.mpr ⟨i,mem_range.mp hi, by rw [nsmul_eq_mul]⟩⟩
  · intro i hi j hj he
    simp only [nsmul_eq_mul] at he
    have h := congrArg ZMod.val (mul_right_cancel₀ ht (add_left_cancel he))
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp (mem_filter.mp hi).1).trans_le hs),
      ZMod.val_natCast_of_lt ((mem_range.mp (mem_filter.mp hj).1).trans_le hs)] at h
  · intro z hz
    obtain ⟨hz,ha⟩ := mem_inter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp ha
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi, by rwa [nsmul_eq_mul]⟩,by rw [nsmul_eq_mul]⟩

lemma split_loss (H : Finset (ZMod p)) (x : ZMod p) {l u : ℕ} (hu : u ≤ s) (hl : s ≤ l) :
    loss (H ∩ arc x t l) (u • t) + loss (H \ arc x t l) (u • t) ≤
    loss H (u • t) + #(H ∩ arc x t s) + #(H ∩ arc (x+(l-s) • t) t s) := by
  let J := arc x t l
  let z := u • t
  let A := (H ∩ J).filter fun a => a+z ∉ H ∩ J
  let B := (H \ J).filter fun a => a+z ∉ H \ J
  let T := (H ∩ arc x t s).image (· - z)
  have hd : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_inter.mp (mem_filter.mp ha).1).2
  have hsub : A ∪ B ⊆ (H.filter fun a => a+z ∉ H) ∪ T ∪ (H ∩ arc (x+(l-s) • t) t s) := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨hm,ho⟩ := mem_filter.mp h
      obtain ⟨hh,hj⟩ := mem_inter.mp hm
      by_cases hn : a+z ∉ H
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hh,hn⟩))
      apply mem_union_right
      refine mem_inter.mpr ⟨hh,?_⟩
      obtain ⟨i,hi,rfl⟩ := mem_arc.mp hj
      have hgt : l ≤ i+u := by
        by_contra! he
        exact ho (mem_inter.mpr ⟨not_not.mp hn, mem_arc.mpr ⟨i+u,he,by
          unfold z; rw [nsmul_eq_mul,Nat.cast_add]; ring⟩⟩)
      exact mem_arc.mpr ⟨i-(l-s),by omega,by
        rw [nsmul_eq_mul, Nat.cast_sub (by omega : l-s ≤ i)]; ring⟩
    · obtain ⟨hm,ho⟩ := mem_filter.mp h
      obtain ⟨hh,hj⟩ := mem_sdiff.mp hm
      by_cases hn : a+z ∉ H
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hh,hn⟩))
      have he : a+z ∈ J := by
        by_contra h'
        exact ho (mem_sdiff.mpr ⟨not_not.mp hn,h'⟩)
      apply mem_union_left
      apply mem_union_right
      refine mem_image.mpr ⟨a+z,mem_inter.mpr ⟨not_not.mp hn,?_⟩,add_sub_cancel_right ..⟩
      obtain ⟨i,hi,hi'⟩ := mem_arc.mp he
      refine mem_arc.mpr ⟨i,?_,hi'⟩
      by_contra! h'
      apply hj
      refine mem_arc.mpr ⟨i-u,by omega,?_⟩
      unfold z at hi'
      rw [nsmul_eq_mul] at hi'
      rw [Nat.cast_sub (by omega : u ≤ i)]
      linear_combination hi'
  change #A + #B ≤ _
  rw [← card_union_of_disjoint hd]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) le_rfl))

lemma drop (H : Finset (ZMod p)) (ht : t ≠ 0) (x y : ZMod p) {l u δ : ℕ}
    (hu : u ≤ s) (hl : s ≤ l) (hp : s ≤ p)
    (h1 : #(H ∩ arc x t s) ≤ δ) (h2 : #(H ∩ arc (x+(l-s) • t) t s) ≤ δ)
    (h3 : #(Hᶜ ∩ arc y t s) ≤ δ) (hy : Disjoint (arc y t s) (arc x t l)) :
    loss (H ∩ arc x t l) (u • t) + u ≤ loss H (u • t) + 3*δ := by
  let F := H \ arc x t l
  have h := variation (s := u) F ht y x
  have hy' : winCount Fᶜ t u y ≤ δ := by
    rw [win_card _ ht _ (hu.trans hp)]
    apply le_trans _ h3
    apply card_le_card
    intro z hz
    obtain ⟨hz,ha⟩ := mem_inter.mp hz
    obtain ⟨i,hi,he⟩ := mem_arc.mp ha
    have hh := (mem_arc (l := s)).mpr ⟨i,hi.trans_le hu,he⟩
    exact mem_inter.mpr ⟨mem_compl.mpr fun hm => mem_compl.mp hz
      (mem_sdiff.mpr ⟨hm,disjoint_left.mp hy hh⟩),hh⟩
  have hx : winCount F t u x = 0 := by
    rw [win_card _ ht _ (hu.trans hp),card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz,ha⟩ := mem_inter.mp hz
    obtain ⟨i,hi,he⟩ := mem_arc.mp ha
    exact (mem_sdiff.mp hz).2 (mem_arc.mpr ⟨i,by omega,he⟩)
  have h' := split_loss (t := t) H x hu hl
  have := winCount_compl F t u y
  unfold F at *
  omega

lemma overlap (E : Finset (ZMod p)) {δ : ℕ} (hδ : 0 < δ)
    (hw : ∀ x, winCount E t s x ≤ 3*δ)
    (A : Finset ℕ) (ha : A ⊆ range (s+1)) (hc : 12*δ ≤ #A)
    (hl : ∀ i ∈ A, loss E (i • t) ≤ 23*δ) : #E ≤ 46*δ := by
  have h1 (x : ZMod p) : #(A.filter fun i => x+i • t ∈ E) ≤ 4*δ := by
    have h := card_le_card (filter_subset_filter (fun i => x+i • t ∈ E) ha)
    rw [range_add_one,filter_insert] at h
    have hh := hw x
    unfold winCount at hh
    split_ifs at h
    · have := card_insert_le s ((range s).filter fun i => x+i • t ∈ E)
      omega
    · omega
  have h2 (i : ℕ) (hi : i ∈ A) : #E - 23*δ ≤ #(E.filter fun x => x+i • t ∈ E) := by
    have h := hl i hi
    unfold loss at h
    have := card_filter_add_card_filter_not (s := E) (fun x => x+i • t ∈ E)
    omega
  have h3 : #A * (#E - 23*δ) ≤ #E * (4*δ) := by
    have h := sum_le_sum h2
    have hh := sum_le_sum (s := E) fun x _ => h1 x
    simp only [card_filter,sum_const,smul_eq_mul] at h hh
    rw [sum_comm] at h
    exact h.trans hh
  by_contra! h
  have h4 := Nat.mul_le_mul_right (#E - 23*δ) hc
  have h5 := Nat.mul_lt_mul_of_pos_left h hδ
  have h6 := Nat.mul_sub_left_distrib (12*δ) #E (23*δ)
  have h7 := Nat.mul_le_mul_left (12*δ) (show 23*δ ≤ #E by omega)
  rw [h6] at h4
  have h8 := Nat.sub_le_iff_le_add.mp (h4.trans h3)
  nlinarith only [h5,h8]

lemma local_bound (H : Finset (ZMod p)) (ht : t ≠ 0) (x y : ZMod p) {l δ : ℕ}
    (hl : s ≤ l) (hp : s ≤ p) (hd : 20*δ ≤ s)
    (h1 : #(H ∩ arc x t s) ≤ δ) (h2 : #(H ∩ arc (x+(l-s) • t) t s) ≤ δ)
    (h3 : #(Hᶜ ∩ arc y t s) ≤ δ) (hy : Disjoint (arc y t s) (arc x t l))
    {U : Finset ℕ} (hu : U ⊆ range (s+1)) (hs : s ∈ U)
    (hb : ∀ i ∈ U, loss H (i • t) + 2 ≤ #U) :
    0 < δ ∧ #(H ∩ arc x t l) ≤ 46*δ := by
  have hc := card_le_card hu
  rw [card_range] at hc
  have h := drop H ht x y (le_refl s) hl hp h1 h2 h3 hy
  have h' := hb s hs
  have hδ : 0 < δ := by omega
  refine ⟨hδ,?_⟩
  let E := H ∩ arc x t l
  have hz : winCount E t s y = 0 := by
    rw [win_card _ ht _ hp,card_eq_zero]
    exact disjoint_iff_inter_eq_empty.mp (hy.symm.mono_left inter_subset_right)
  have hw (a : ZMod p) : winCount E t s a ≤ 3*δ := by
    have hv := variation (s := s) E ht a y
    rw [hz] at hv
    unfold E at hv ⊢
    omega
  let A := U \ range (s-20*δ)
  have ha : #U - (s-20*δ) ≤ #A := by
    simpa only [card_range] using le_card_sdiff (range (s-20*δ)) U
  apply overlap E hδ hw A (sdiff_subset.trans hu) (by omega)
  intro i hi
  obtain ⟨hi,hlo⟩ := mem_sdiff.mp hi
  rw [mem_range] at hlo
  have hhi := Nat.le_of_lt_succ (mem_range.mp (hu hi))
  have hv := drop H ht x y hhi hl hp h1 h2 h3 hy
  have := hb i hi
  unfold E
  omega

end Dow.Trim
