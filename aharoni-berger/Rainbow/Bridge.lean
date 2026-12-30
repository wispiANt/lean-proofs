module
public import Rainbow.Basis

@[expose] public section
namespace Rainbow
open Classical Finset
variable {I X Y : Type} {E : Board I X Y} {R : Finset I} {T : Picks I X Y}

theorem size_le (h : Valid E R T) : T.card ≤ R.card :=
  card_le_card_of_injOn Prod.fst (fun _ he => (h.1 _ he).1) h.2.1

theorem maximum_exists (E : Board I X Y) (R : Finset I) : ∃ s, Maximum E R s := by
  let p := fun s => ∃ T, Valid E R T ∧ T.card = s
  have hz : p 0 := ⟨∅, by simp [Valid], rfl⟩
  exact ⟨Nat.findGreatest p R.card, Nat.findGreatest_spec (Nat.zero_le _) hz,
    fun T h => Nat.le_findGreatest (P := p) (size_le h) ⟨T,h,rfl⟩⟩

theorem extend {i : I} {b : X × Y} (h : Valid E R T)
    (hi : i ∈ R) (hb : b ∈ E i) (hc : i ∉ T.image Prod.fst)
    (hx : b.1 ∉ T.image (fun e => e.2.1)) (hy : b.2 ∉ T.image (fun e => e.2.2)) :
    Valid E R (insert (i,b) T) := by
  have hn : (i,b) ∉ T := fun he => hc (mem_image_of_mem Prod.fst he)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact ⟨hi,hb⟩
    · exact h.1 _ he
  · rw [coe_insert, Set.injOn_insert hn]
    exact ⟨h.2.1, fun ⟨e,he,eq⟩ => hc (mem_image.mpr ⟨e,he,eq⟩)⟩
  · rw [coe_insert, Set.injOn_insert hn]
    exact ⟨h.2.2.1, fun ⟨e,he,eq⟩ => hx (mem_image.mpr ⟨e,he,eq⟩)⟩
  · rw [coe_insert, Set.injOn_insert hn]
    exact ⟨h.2.2.2, fun ⟨e,he,eq⟩ => hy (mem_image.mpr ⟨e,he,eq⟩)⟩

theorem replace_at {i : I} {b : X × Y} (h : Valid E R T)
    (hi : i ∈ R) (hb : b ∈ E i) (hc : i ∉ T.image Prod.fst)
    (hx : b.1 ∈ T.image (fun e => e.2.1)) (hy : b.2 ∉ T.image (fun e => e.2.2)) :
    let U := insert (i,b) (T.filter fun e => e.2.1 ≠ b.1)
    Valid E R U ∧ U.image (fun e => e.2.1) = T.image (fun e => e.2.1) := by
  let V := T.filter fun e => e.2.1 ≠ b.1
  have sub : V ⊆ T := filter_subset _ _
  have hs : (V : Set (I × X × Y)) ⊆ T := sub
  have hv : Valid E R V := ⟨fun e he => h.1 e (sub he), h.2.1.mono hs,
    h.2.2.1.mono hs, h.2.2.2.mono hs⟩
  refine ⟨extend hv hi hb (fun H => hc (image_mono _ sub H)) ?_
    (fun H => hy (image_mono _ sub H)), ?_⟩
  · rintro H
    obtain ⟨e,he,eq⟩ := mem_image.mp H
    exact (mem_filter.mp he).2 eq
  · rw [image_insert]
    apply Subset.antisymm
    · exact insert_subset hx (image_mono _ sub)
    · intro x hx'
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx'
      by_cases eq : e.2.1 = b.1
      · exact mem_insert.mpr (.inl eq)
      · exact mem_insert.mpr (.inr (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,eq⟩,rfl⟩))

theorem component {s : ℕ} (hs : Maximum E R s) (lt : s < R.card) :
    ∃ S ⊆ R, ∃ P : Finset X, P.card = s ∧ S.card = s + 1 ∧ Closed E S P := by
  obtain ⟨T,ht,hts⟩ := hs.1
  have ct : (T.image Prod.fst).card = s := (card_image_iff.mpr ht.2.1).trans hts
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card (ct.trans_lt lt)
  let S := insert i (T.image Prod.fst)
  let P := T.image (fun e => e.2.1)
  have cp : P.card = s := (card_image_iff.mpr ht.2.2.1).trans hts
  have sub : S ⊆ R := by
    apply insert_subset hi
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    exact (ht.1 e he).1
  have hT : Valid E S T := ⟨fun e he =>
    ⟨mem_insert_of_mem (mem_image_of_mem Prod.fst he), (ht.1 e he).2⟩, ht.2⟩
  refine ⟨S,sub,P,cp,(card_insert_of_notMem hn).trans (congrArg Nat.succ ct),
    {U | Valid E S U ∧ U.image (fun e => e.2.1) = P}, ⟨T,hT,rfl⟩, ?_⟩
  intro U hU
  obtain ⟨hu,eq⟩ := hU
  refine ⟨hu,eq,?_⟩
  intro j hj hj' b hb hy
  have hx : b.1 ∈ U.image (fun e => e.2.1) := by
    by_contra hn'
    have hv : Valid E R U :=
      ⟨fun e he => ⟨sub (hu.1 e he).1, (hu.1 e he).2⟩, hu.2⟩
    have bad := hs.2 _ (extend hv (sub hj) hb hj' hn' hy)
    have fresh : (j,b) ∉ U := fun h => hj' (mem_image_of_mem Prod.fst h)
    have cu : U.card = s := (card_image_iff.mpr hu.2.2.1).symm.trans
      ((congrArg Finset.card eq).trans cp)
    rw [card_insert_of_notMem fresh, cu] at bad
    omega
  have step := replace_at hu hj hb hj' hx hy
  exact ⟨eq ▸ hx, step.1, step.2.trans eq⟩

theorem bridge [Fintype X] [Fintype Y] {s d k : ℕ}
    (hs : Maximum E R s) (lt : s < R.card) (hr : Rows E R (s+d))
    (hk : Lower d k) : k ≤ s := by
  obtain ⟨S,sub,P,cp,cs,h⟩ := component hs lt
  rw [← cp]
  exact hk.2 E S P (by omega) (by rw [cp]; exact fun i hi => hr i (sub hi)) h

theorem linear (d : ℕ) : Lower d d := by
  refine ⟨id, ?_⟩
  intro I X Y _ _ E R P hc hr h
  obtain ⟨A,⟨T,ht⟩,ha⟩ := h
  obtain ⟨hv,hp,hm⟩ := ha T ht
  have ht' : T.card = P.card := (card_image_iff.mpr hv.2.2.1).symm.trans
    (congrArg Finset.card hp)
  have ci := card_image_iff.mpr hv.2.1
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.image Prod.fst).card < R.card by omega)
  let Q := T.image (fun e => e.2.2)
  have cq : Q.card = P.card := (card_image_iff.mpr hv.2.2.2).trans ht'
  let B := (E i).filter fun b => b.2 ∈ Q
  have hB : B.card ≤ Q.card := card_le_card_of_injOn Prod.snd
    (fun _ hb => (mem_filter.mp hb).2)
    ((hr i hi).2.2.mono (show (B : Set (X × Y)) ⊆ E i from filter_subset _ _))
  have hC : (E i \ B).card ≤ P.card := by
    apply card_le_card_of_injOn Prod.fst _ ((hr i hi).2.1.mono
      (show (↑(E i \ B) : Set (X × Y)) ⊆ E i from sdiff_subset))
    intro b hb
    obtain ⟨he,hne⟩ := mem_sdiff.mp hb
    exact (hm i hi hn b he (fun hh => hne (mem_filter.mpr ⟨he,hh⟩))).1
  rw [card_sdiff_of_subset (show B ⊆ E i from filter_subset _ _)] at hC
  have := (hr i hi).1
  omega

theorem full_of_lower [Fintype X] [Fintype Y] {m : ℕ} (hr : Rows E R m)
    (h : ∀ s < R.card, s ≤ m ∧ ∃ k, Lower (m-s) k ∧ s < k) : Full E R := by
  obtain ⟨s,hs⟩ := maximum_exists E R
  obtain ⟨T,ht,he⟩ := hs.1
  have le := size_le ht
  by_cases lt : s < R.card
  · obtain ⟨hm,k,hk,hlt⟩ := h s lt
    exact False.elim (hlt.not_ge (bridge hs lt (by rw [Nat.add_sub_of_le hm]; exact hr) hk))
  · exact ⟨T,ht,by omega⟩

theorem greedy [Fintype X] [Fintype Y] {m : ℕ} (hr : Rows E R m)
    (hm : ∀ s < R.card, 2*s < m) : Full E R := by
  apply full_of_lower hr
  intro s hs
  have := hm s hs
  exact ⟨by omega,_,linear (m-s),by omega⟩

end Rainbow
