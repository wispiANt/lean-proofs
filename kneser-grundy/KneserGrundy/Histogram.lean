module

public import KneserGrundy.Distribution
public import KneserGrundy.Finite

@[expose] public section

open Finset

namespace KneserGrundy

namespace Histogram

variable {t r k N : ℕ}

/-- Include the first point or skip it when extending the alphabet. -/
private def skip (t : ℕ) : Finset (Fin t) ↪ Finset (Fin (t+1)) :=
  ⟨map (Fin.succEmb t), map_injective _⟩

private theorem zero_skip (a : Finset (Fin t)) : 0 ∉ skip t a := by
  intro h
  obtain ⟨i, _, he⟩ := mem_map.mp h
  exact i.succ_ne_zero he

private theorem succ_skip (a : Finset (Fin t)) (i : Fin t) :
    i.succ ∈ skip t a ↔ i ∈ a := mem_map' (Fin.succEmb t)

private def takeZero (t : ℕ) : Finset (Fin t) ↪ Finset (Fin (t+1)) where
  toFun a := insert 0 (skip t a)
  inj' := by
    intro a b he
    have h := congrArg (fun x : Finset (Fin (t+1)) => x.erase 0) he
    apply (skip t).injective
    simpa only [erase_insert (zero_skip _)] using h

private theorem zero_take (a : Finset (Fin t)) : 0 ∈ takeZero t a := mem_insert_self _ _

private theorem succ_take (a : Finset (Fin t)) (i : Fin t) :
    i.succ ∈ takeZero t a ↔ i ∈ a := by
  exact (mem_insert.trans (or_iff_right i.succ_ne_zero)).trans (succ_skip _ _)

private theorem card_skip (a : Finset (Fin t)) : #(skip t a) = #a := card_map (Fin.succEmb t)

private theorem card_take (a : Finset (Fin t)) : #(takeZero t a) = #a + 1 :=
  (card_insert_of_notMem (zero_skip a)).trans (congrArg Nat.succ (card_skip a))

private theorem decompose (a : Finset (Fin (t+1))) :
    (∃ b, a = takeZero t b) ∨ (∃ b, a = skip t b) := by
  let b := univ.filter fun i : Fin t => i.succ ∈ a
  by_cases h : 0 ∈ a
  · left
    refine ⟨b, ?_⟩
    ext i
    cases i using Fin.cases with
    | zero => exact iff_of_true h (zero_take _)
    | succ i => simp [succ_take, b]
  · right
    refine ⟨b, ?_⟩
    ext i
    cases i using Fin.cases with
    | zero => exact iff_of_false h (zero_skip _)
    | succ i => simp [succ_skip, b]

private theorem lex_tail {a b : Finset (Fin t)} {A B : Finset (Fin (t+1))}
    (ha : ∀ i : Fin t, i.succ ∈ A ↔ i ∈ a) (hb : ∀ i : Fin t, i.succ ∈ B ↔ i ∈ b)
    (hz : 0 ∈ A ↔ 0 ∈ B) (h : LexBefore A B) : LexBefore a b := by
  obtain ⟨x, hx, hnx, hm⟩ := h
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x := x)
    (fun he => hnx (he.symm ▸ hz.mp (he ▸ hx)))
  exact ⟨i, (ha i).mp hx, fun h => hnx ((hb i).mpr h),
    fun j hj hnj => Fin.succ_lt_succ_iff.mp
      (hm _ ((hb j).mpr hj) (fun h => hnj ((ha j).mp h)))⟩

private abbrev lastPoint (i : Fin t) := i.val + 1

private theorem sup_skip (a : Finset (Fin t)) (h : a.Nonempty) :
    (skip t a).sup lastPoint = a.sup lastPoint + 1 := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact Nat.succ_le_succ (le_sup (f := lastPoint) hi)
  · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup a h lastPoint
    rw [he]
    exact le_sup (f := lastPoint) ((succ_skip a i).mpr hi)

private theorem sup_take (a : Finset (Fin t)) :
    (takeZero t a).sup lastPoint = a.sup lastPoint + 1 := by
  change (insert 0 (skip t a)).sup lastPoint = _
  rcases a.eq_empty_or_nonempty with h|h
  · subst a
    simp [lastPoint, skip]
  rw [sup_insert, sup_skip a h]
  exact max_eq_right (Nat.succ_le_succ (Nat.zero_le _))

private structure Initial (t r k : ℕ) (I : Finset (Finset (Fin t))) : Prop where
  card : #I = k
  uniform : ∀ a ∈ I, #a = r
  lex : ∀ b ∈ I, ∀ a, #a = r → LexBefore a b → a ∈ I
  count : ∀ j : ℕ, #(I.filter fun a => a.sup lastPoint = j) = Finite.hist t r k j

private theorem Initial.full {I : Finset (Finset (Fin t))} (h : Initial t r k I)
    (hk : t.choose r ≤ k) (a : Finset (Fin t)) (ha : #a = r) : a ∈ I := by
  have he : I = univ.powersetCard r := by
    refine eq_of_subset_of_card_le (fun b hb =>
      mem_powersetCard.mpr ⟨subset_univ _, h.uniform b hb⟩) ?_
    simpa [card_powersetCard, h.card] using hk
  rw [he]
  exact mem_powersetCard.mpr ⟨subset_univ _, ha⟩

private theorem filter_lift (e : Finset (Fin t) ↪ Finset (Fin (t+1)))
    (I : Finset (Finset (Fin t)))
    (he : ∀ a ∈ I, (e a).sup lastPoint = a.sup lastPoint + 1) (j : ℕ) :
    #((I.map e).filter fun a => a.sup lastPoint = j) =
      #(I.filter fun a => a.sup lastPoint + 1 = j) := by
  rw [filter_map, card_map]
  congr 1
  exact filter_congr fun a ha => by simp [he a ha]

private theorem step {A B : Finset (Finset (Fin t))}
    (hk : 0 < k) (hA : Initial t r (min k (t.choose r)) A)
    (hB : Initial t (r+1) (k - t.choose r) B) :
    Initial (t+1) (r+1) k (A.map (takeZero t) ∪ B.map (skip t)) := by
  have hd : Disjoint (A.map (takeZero t)) (B.map (skip t)) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨u, _, rfl⟩ := mem_map.mp ha
    obtain ⟨v, _, he⟩ := mem_map.mp hb
    exact zero_skip v (he.symm ▸ zero_take u)
  constructor
  · rw [card_union_of_disjoint hd, card_map, card_map, hA.card, hB.card]
    omega
  · intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp h
      rw [card_take, hA.uniform _ hb]
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp h
      rw [card_skip, hB.uniform _ hb]
  · intro b hb a hc hlex
    rcases mem_union.mp hb with h|h
    · obtain ⟨v, hv, rfl⟩ := mem_map.mp h
      rcases decompose a with ⟨u, rfl⟩|⟨u, rfl⟩
      · rw [card_take] at hc
        exact mem_union_left _ (mem_map_of_mem _ (hA.lex v hv u (Nat.succ.inj hc)
          (lex_tail (succ_take u) (succ_take v) (iff_of_true (zero_take u) (zero_take v)) hlex)))
      · obtain ⟨i, _, _, hm⟩ := hlex
        exact (not_lt_of_ge (Fin.zero_le i) (hm _ (zero_take v) (zero_skip u))).elim
    · obtain ⟨v, hv, rfl⟩ := mem_map.mp h
      rcases decompose a with ⟨u, rfl⟩|⟨u, rfl⟩
      · have hp := card_pos.mpr (show B.Nonempty from ⟨v, hv⟩)
        rw [hB.card] at hp
        rw [card_take] at hc
        exact mem_union_left _ (mem_map_of_mem _ (hA.full (by omega) u (Nat.succ.inj hc)))
      · rw [card_skip] at hc
        exact mem_union_right _ (mem_map_of_mem _ (hB.lex v hv u hc
          (lex_tail (succ_skip u) (succ_skip v) (iff_of_false (zero_skip u) (zero_skip v)) hlex)))
  · intro j
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd),
      filter_lift _ A (fun a _ => sup_take a),
      filter_lift _ B (fun a ha => sup_skip a (card_pos.mp (by rw [hB.uniform a ha]; omega)))]
    cases j with
    | zero => simp [Finite.hist]
    | succ j =>
      simp only [Finite.hist, ite_eq_right hk.ne', Nat.add_right_cancel_iff, hA.count, hB.count]

private theorem hist_zero (t r j : ℕ) : Finite.hist t r 0 j = 0 := by
  cases t <;> cases r <;> cases j <;> simp [Finite.hist]

private theorem initial_empty (t r : ℕ) : Initial t r 0 ∅ :=
  ⟨rfl, by simp, by simp, by simp [hist_zero]⟩

private theorem initial_zero (t : ℕ) (hk : k ≤ t.choose 0) :
    ∃ I, Initial t 0 k I := by
  simp at hk
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    exact ⟨_, initial_empty _ _⟩
  have he : k = 1 := by omega
  subst k
  refine ⟨{∅}, by simp, by simp, ?_, ?_⟩
  · intro b hb a ha _
    exact mem_singleton.mpr (card_eq_zero.mp ha)
  · intro j
    by_cases hj : j = 0
    · subst j
      simp [Finite.hist, filter_singleton]
    · simp [Finite.hist, hj, Ne.symm hj]

private theorem initial (hk : k ≤ t.choose r) : ∃ I, Initial t r k I := by
  induction t generalizing r k with
  | zero =>
    cases r with
    | zero => exact initial_zero _ hk
    | succ r =>
      have he : k = 0 := by simpa using hk
      subst k
      exact ⟨_, initial_empty _ _⟩
  | succ t ih =>
    cases r with
    | zero => exact initial_zero _ hk
    | succ r =>
      rcases Nat.eq_zero_or_pos k with h|h
      · subst k
        exact ⟨_, initial_empty _ _⟩
      rw [Nat.choose_succ_succ] at hk
      obtain ⟨A, hA⟩ := ih (r := r) (min_le_right k _)
      obtain ⟨B, hB⟩ := ih (r := r.succ) (k := k - t.choose r) (by omega)
      exact ⟨_, step h hA hB⟩

private def extend (ht : t ≤ N) : Finset (Fin t) ↪ Finset (Fin N) :=
  ⟨map (Fin.castLEEmb ht), map_injective _⟩

private theorem extend_surj (ht : t ≤ N) {a : Finset (Fin N)} (hs : ∀ i ∈ a, i.val < t) :
    ∃ b, a = extend ht b := by
  refine ⟨univ.filter fun i => Fin.castLEEmb ht i ∈ a, ?_⟩
  ext x
  constructor
  · intro hx
    let i : Fin t := ⟨x.val, hs x hx⟩
    exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2

private theorem lex_extend (ht : t ≤ N) {a b : Finset (Fin t)}
    (h : LexBefore (extend ht a) (extend ht b)) : LexBefore a b := by
  obtain ⟨x, hx, hnx, hm⟩ := h
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  exact ⟨i, hi, fun h => hnx (mem_map_of_mem _ h), fun j hj hnj =>
    hm _ (mem_map_of_mem (Fin.castLEEmb ht) hj) (fun h => hnj ((mem_map' _).mp h))⟩

end Histogram

open Histogram

/-- Realize the recursive histogram by the initial lexicographic segment of
r-subsets supported on the first t points of an ambient alphabet of size N. -/
theorem exists_hist {N t r k : ℕ} (ht : t ≤ N) (hk : k ≤ t.choose r) :
    ∃ I : Finset (Finset (Fin N)), #I = k ∧ (∀ s ∈ I, #s = r) ∧
      (∀ s ∈ I, ∀ i ∈ s, i.val < t) ∧
      (∀ b ∈ I, ∀ a : Finset (Fin N), #a = r → (∀ i ∈ a, i.val < t) →
        LexBefore a b → a ∈ I) ∧
      ∀ j : ℕ, #(I.filter fun a => (a.sup fun i => i.val+1) = j) = Finite.hist t r k j := by
  obtain ⟨A, hA⟩ := initial hk
  refine ⟨A.map (extend ht), (card_map _).trans hA.card, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hs
    exact (card_map (Fin.castLEEmb ht)).trans (hA.uniform _ hb)
  · intro s hs i hi
    obtain ⟨b, _, rfl⟩ := mem_map.mp hs
    obtain ⟨x, _, rfl⟩ := mem_map.mp hi
    exact x.isLt
  · intro b hb a hc hs hlex
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
    obtain ⟨u, rfl⟩ := extend_surj ht hs
    exact mem_map_of_mem _ (hA.lex v hv u ((card_map (Fin.castLEEmb ht)).symm.trans hc)
      (lex_extend ht hlex))
  · intro j
    rw [filter_map, card_map, ← hA.count j]
    congr 1
    apply filter_congr
    intro a _
    change (a.map (Fin.castLEEmb ht)).sup lastPoint = j ↔ _
    rw [sup_map]
    rfl

end KneserGrundy
