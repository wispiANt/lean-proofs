module

public import Alspach.KS5Quint
public import Alspach.Langford.Main

@[expose] public section

/-!
# KS5, part 2: difference quintuples from Langford triples (V §7.3, all large `r`)

V's construction, used in all five cases of Lemma 12: a Langford sequence of order `m` and
defect `d` gives `m` difference triples `{i, x i, y i}`, `i + x i = y i`, `d ≤ i < d + m`,
partitioning `T = {d, ..., d + 3m - 1}` (`Langford.Triples`). Adding 1 to every element
gives triples `{a, b, c}` with `a + b = c + 1`, partitioning `{d+1, ..., d+3m}`; each takes a pair
of consecutive integers `{p, p+1}` from `{d+3m+1, ..., d+5m}` and `{a, b, c, p, p+1}` is a
difference quintuple (`a + b + p = c + (p + 1)`): `quints_perfect`.

A hooked Langford sequence partitions `T = {d, ..., d+3m} \ {d+3m-1}`. Adding 1 to every element
except the top one `t = d + 3m` gives `m - 1` triples with `a + b = c + 1` and one with
`a + b = t + 2`; the first take the consecutive pairs of `{d+3m+1, ..., d+5m-2}`, the last the
pair `{d+5m-1, d+5m+1}`: `quints_hooked`, a partition of `{d+1, ..., d+5m-1} ∪ {d+5m+1}`.

The triple slots are pairwise distinct: `Triples` lists `3m` slots covering a `3m`-set
(`slots_of_triples`, via `Finset.injOn_of_card_image_eq`).
-/

namespace Alspach
namespace KS5

open Finset

variable {n : ℕ} [NeZero n]

/-! ## One quintuple from a triple and a pair -/

theorem nodup5 {v0 v1 v2 v3 v4 : ℕ} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h04 : v0 ≠ v4) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h23 : v2 ≠ v3)
    (h24 : v2 ≠ v4) (h34 : v3 ≠ v4) : [v0, v1, v2, v3, v4].Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2
    ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩⟩⟩⟩ <;>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h <;> omega

/-- `a + b = c + k` with `k < b`, and a pair `{p, p + k}` above `c`: the base 5-cycle
`(0, a, a + b, a + b + p, c)` has differences `a, b, p, p + k, c`. -/
theorem quint_ab {a b c p k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hkb : k < b) (hsum : a + b = c + k)
    (hd : [a, b, p, p + k, c].Nodup) (hcp : c < p) (hn : 2 * (p + k) < n) :
    Quints n [a, b, p, p + k, c].toFinset 1 := by
  refine quint_nat (v0 := 0) (v1 := a) (v2 := a + b) (v3 := a + b + p) (v4 := c) ?_ ?_ hd ?_
    (adj_of (Or.inl (by omega))) (adj_of (Or.inl rfl)) (adj_of (Or.inl rfl))
    (adj_of (Or.inr (by omega))) (adj_of (Or.inr (by omega)))
  · exact nodup5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    omega
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    omega

/-- Gluing `Quints` over a family of pairwise disjoint sets. -/
theorem quints_biUnion {I : Finset ℕ} {Q : ℕ → Finset ℕ} (hQ : ∀ i ∈ I, Quints n (Q i) 1)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ v ∈ Q i, v ∉ Q j)
    (hb : ∀ i ∈ I, ∀ s ∈ Q i, 1 ≤ s ∧ 2 * s ≤ n) : Quints n (I.biUnion Q) I.card := by
  induction I using Finset.induction_on with
  | empty => simpa using (quints_empty (n := n))
  | insert a I ha ih =>
    have ih' := ih (fun i hi => hQ i (mem_insert_of_mem hi))
      (fun i hi j hj hij => hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
      (fun i hi => hb i (mem_insert_of_mem hi))
    rw [biUnion_insert, card_insert_of_notMem ha]
    refine quints_union' (hQ a (mem_insert_self a I)) ih' (fun s => mem_union) ?_
      (hb a (mem_insert_self a I)) ?_ (by omega)
    · intro s hs hs'
      obtain ⟨j, hj, hsj⟩ := mem_biUnion.1 hs'
      exact hdisj a (mem_insert_self a I) j (mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj)) s hs hsj
    · intro s hs
      obtain ⟨j, hj, hsj⟩ := mem_biUnion.1 hs
      exact hb j (mem_insert_of_mem hj) s hsj

/-! ## Distinct slots -/

/-- The slot map `(i, 0) ↦ i`, `(i, 1) ↦ x i`, `(i, 2) ↦ y i`. -/
def slot (x y : ℕ → ℕ) (p : ℕ × ℕ) : ℕ := if p.2 = 0 then p.1 else if p.2 = 1 then x p.1 else y p.1

@[simp] theorem slot0 (x y : ℕ → ℕ) (i : ℕ) : slot x y (i, 0) = i := by simp [slot]
@[simp] theorem slot1 (x y : ℕ → ℕ) (i : ℕ) : slot x y (i, 1) = x i := by simp [slot]
@[simp] theorem slot2 (x y : ℕ → ℕ) (i : ℕ) : slot x y (i, 2) = y i := by simp [slot]

/-- A triple system: the `3m` slots are distinct (`key`) and cover `T` (`mem`). -/
theorem slots_of_triples {d m : ℕ} {T : Finset ℕ} (hT : Langford.Triples d m T) :
    ∃ x y : ℕ → ℕ, (∀ i, d ≤ i → i < d + m → i + x i = y i) ∧
      (∀ i j a b, d ≤ i → i < d + m → d ≤ j → j < d + m → a < 3 → b < 3 →
        slot x y (i, a) = slot x y (j, b) → i = j ∧ a = b) ∧
      ∀ v, v ∈ T ↔ ∃ i, d ≤ i ∧ i < d + m ∧ (v = i ∨ v = x i ∨ v = y i) := by
  obtain ⟨x, y, hcard, hsum, hmem⟩ := hT
  set Dm := (Ico d (d + m)) ×ˢ (range 3) with hDm
  have himg : Dm.image (slot x y) = T := by
    ext v
    rw [hmem, mem_image]
    constructor
    · rintro ⟨⟨i, a⟩, hp, hv⟩
      simp only [hDm, mem_product, mem_Ico, mem_range] at hp
      refine ⟨i, hp.1.1, hp.1.2, ?_⟩
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
      · rw [slot0] at hv; exact Or.inl hv.symm
      · rw [slot1] at hv; exact Or.inr (Or.inl hv.symm)
      · rw [slot2] at hv; exact Or.inr (Or.inr hv.symm)
    · rintro ⟨i, h1, h2, hv⟩
      have hi : i ∈ Ico d (d + m) := mem_Ico.2 ⟨h1, h2⟩
      rcases hv with hv | hv | hv
      · exact ⟨(i, 0), mem_product.2 ⟨hi, by simp⟩, by rw [slot0, hv]⟩
      · exact ⟨(i, 1), mem_product.2 ⟨hi, by simp⟩, by rw [slot1, hv]⟩
      · exact ⟨(i, 2), mem_product.2 ⟨hi, by simp⟩, by rw [slot2, hv]⟩
  have hinj : Set.InjOn (slot x y) Dm := by
    apply Finset.injOn_of_card_image_eq
    rw [himg, hcard, hDm, card_product, Nat.card_Ico, card_range]
    omega
  refine ⟨x, y, hsum, fun i j a b h1 h2 h3 h4 h5 h6 h => ?_, hmem⟩
  have := hinj (mem_coe.2 (mem_product.2 ⟨mem_Ico.2 ⟨h1, h2⟩, mem_range.2 h5⟩))
    (mem_coe.2 (mem_product.2 ⟨mem_Ico.2 ⟨h3, h4⟩, mem_range.2 h6⟩)) h
  exact Prod.mk.inj this

theorem slot_cases {x y : ℕ → ℕ} {i a : ℕ} (ha : a < 3) :
    slot x y (i, a) = i ∨ slot x y (i, a) = x i ∨ slot x y (i, a) = y i := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;> simp

/-- Membership in the quintuple `{i+1, x i+1, p, q, y i+1}`. -/
theorem mem_Q5 {x y : ℕ → ℕ} {i v p q : ℕ} :
    v ∈ [i + 1, x i + 1, p, q, y i + 1].toFinset ↔
      (∃ a, a < 3 ∧ v = slot x y (i, a) + 1) ∨ v = p ∨ v = q := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h | h)
    · exact Or.inl ⟨0, by omega, by rw [slot0]; exact h⟩
    · exact Or.inl ⟨1, by omega, by rw [slot1]; exact h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨2, by omega, by rw [slot2]; exact h⟩
  · rintro (⟨a, ha, h⟩ | h | h)
    · rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
      · rw [slot0] at h; exact Or.inl h
      · rw [slot1] at h; exact Or.inr (Or.inl h)
      · rw [slot2] at h; exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem distinct3 {x y : ℕ → ℕ} {d m : ℕ}
    (key : ∀ i j a b, d ≤ i → i < d + m → d ≤ j → j < d + m → a < 3 → b < 3 →
      slot x y (i, a) = slot x y (j, b) → i = j ∧ a = b) :
    ∀ i, d ≤ i → i < d + m → i ≠ x i ∧ i ≠ y i ∧ x i ≠ y i := by
  intro i h1 h2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := key i i 0 1 h1 h2 h1 h2 (by omega) (by omega) (by rw [slot0, slot1]; exact h); omega
  · have := key i i 0 2 h1 h2 h1 h2 (by omega) (by omega) (by rw [slot0, slot2]; exact h); omega
  · have := key i i 1 2 h1 h2 h1 h2 (by omega) (by omega) (by rw [slot1, slot2]; exact h); omega

/-! ## Perfect (Langford) case -/

/-- V §7.3, Langford case: triples partitioning `{d, ..., d+3m-1}` give a `(5^{mn})`-decomposition
of `⟨{d+1, ..., d+5m}⟩_n`. -/
theorem quints_perfect {d m : ℕ} (hd : 1 ≤ d) (hT : Langford.Triples d m (Icc d (d + 3 * m - 1)))
    (hn : 2 * (d + 5 * m) < n) : Quints n (Icc (d + 1) (d + 5 * m)) m := by
  obtain ⟨x, y, hsum, key, hmem⟩ := slots_of_triples hT
  have hsl : ∀ i a, d ≤ i → i < d + m → a < 3 →
      d ≤ slot x y (i, a) ∧ slot x y (i, a) ≤ d + 3 * m - 1 := by
    intro i a h1 h2 ha
    have := (hmem (slot x y (i, a))).2 ⟨i, h1, h2, slot_cases ha⟩
    rw [mem_Icc] at this
    exact this
  have hdis := distinct3 key
  obtain ⟨Q, hQd⟩ : ∃ Q : ℕ → Finset ℕ, ∀ i, Q i = [i + 1, x i + 1, d + 3 * m + 1 + 2 * (i - d),
      d + 3 * m + 1 + 2 * (i - d) + 1, y i + 1].toFinset := ⟨_, fun _ => rfl⟩
  have hq := quints_biUnion (n := n) (I := Ico d (d + m)) (Q := Q)
    (fun i hi => by
      rw [hQd]
      rw [mem_Ico] at hi
      have s0 := hsl i 0 hi.1 hi.2 (by omega)
      have s1 := hsl i 1 hi.1 hi.2 (by omega)
      have s2 := hsl i 2 hi.1 hi.2 (by omega)
      simp only [slot0, slot1, slot2] at s0 s1 s2
      have h2 := hdis i hi.1 hi.2
      have h3 := hsum i hi.1 hi.2
      exact quint_ab (a := i + 1) (b := x i + 1) (c := y i + 1)
        (p := d + 3 * m + 1 + 2 * (i - d)) (k := 1) (by omega) le_rfl (by omega) (by omega)
        (nodup5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)) (by omega) (by omega))
    (fun i hi j hj hij v h1 h2 => by
      rw [mem_Ico] at hi hj
      rw [hQd, mem_Q5] at h1 h2
      rcases h1 with ⟨a, ha, h1⟩ | h1 | h1 <;> rcases h2 with ⟨b, hb, h2⟩ | h2 | h2
      · exact hij (key i j a b hi.1 hi.2 hj.1 hj.2 ha hb (by omega)).1
      all_goals first
        | (have := hsl i a hi.1 hi.2 ha; omega)
        | (have := hsl j b hj.1 hj.2 hb; omega)
        | omega)
    (fun i hi v hv => by
      rw [mem_Ico] at hi
      rw [hQd, mem_Q5] at hv
      rcases hv with ⟨a, ha, hv⟩ | hv | hv
      · have := hsl i a hi.1 hi.2 ha; omega
      all_goals omega)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hq
  refine quints_congr hq (fun v => ?_)
  rw [mem_biUnion, mem_Icc]
  constructor
  · rintro ⟨i, hi, hv⟩
    rw [mem_Ico] at hi
    rw [hQd, mem_Q5] at hv
    rcases hv with ⟨a, ha, hv⟩ | hv | hv
    · have := hsl i a hi.1 hi.2 ha; omega
    all_goals omega
  · intro hv
    by_cases hlo : v ≤ d + 3 * m
    · obtain ⟨i, h1, h2, h3⟩ := (hmem (v - 1)).1 (by rw [mem_Icc]; omega)
      refine ⟨i, mem_Ico.2 ⟨h1, h2⟩, ?_⟩
      rw [hQd]
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · refine ⟨d + (v - (d + 3 * m + 1)) / 2, mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
      rw [hQd]
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      omega

/-! ## Hooked case -/

/-- V §7.3, hooked Langford case: triples partitioning `{d, ..., d+3m} \ {d+3m-1}` give a
`(5^{mn})`-decomposition of `⟨{d+1, ..., d+5m-1} ∪ {d+5m+1}⟩_n`. -/
theorem quints_hooked {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hT : Langford.Triples d m ((Icc d (d + 3 * m)).erase (d + 3 * m - 1)))
    (hn : 2 * (d + 5 * m + 1) < n) :
    Quints n (insert (d + 5 * m + 1) (Icc (d + 1) (d + 5 * m - 1))) m := by
  obtain ⟨x, y, hsum, key, hmem⟩ := slots_of_triples hT
  have hT' : ∀ v, v ∈ (Icc d (d + 3 * m)).erase (d + 3 * m - 1) ↔
      d ≤ v ∧ v ≤ d + 3 * m ∧ v ≠ d + 3 * m - 1 := by
    intro v
    rw [mem_erase, mem_Icc]
    tauto
  have hsl : ∀ i a, d ≤ i → i < d + m → a < 3 →
      d ≤ slot x y (i, a) ∧ slot x y (i, a) ≤ d + 3 * m ∧ slot x y (i, a) ≠ d + 3 * m - 1 :=
    fun i a h1 h2 ha => (hT' _).1 ((hmem _).2 ⟨i, h1, h2, slot_cases ha⟩)
  have hdis := distinct3 key
  -- the special triple, the one containing the top element `d + 3m`
  obtain ⟨s, hs1, hs2, hs3⟩ := (hmem (d + 3 * m)).1 ((hT' _).2 ⟨by omega, le_rfl, by omega⟩)
  have hys : y s = d + 3 * m := by
    have a := hsl s 1 hs1 hs2 (by omega)
    have b := hsum s hs1 hs2
    have c := hsl s 2 hs1 hs2 (by omega)
    simp only [slot1, slot2] at a c
    omega
  -- every other slot is at most `d + 3m - 2`
  have hlow : ∀ i a, d ≤ i → i < d + m → a < 3 → i ≠ s → slot x y (i, a) ≤ d + 3 * m - 2 := by
    intro i a h1 h2 ha his
    have h := hsl i a h1 h2 ha
    by_contra hc
    have : slot x y (i, a) = slot x y (s, 2) := by rw [slot2, hys]; omega
    exact his (key i s a 2 h1 h2 hs1 hs2 ha (by omega) this).1
  obtain ⟨P, hPd⟩ : ∃ P : ℕ → ℕ, ∀ i, P i = if i < s then d + 3 * m + 1 + 2 * (i - d)
      else d + 3 * m - 1 + 2 * (i - d) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : ℕ → Finset ℕ, ∀ i, Q i = [i + 1, x i + 1, P i, P i + 1, y i + 1].toFinset :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Qs, hQsd⟩ : ∃ Qs : Finset ℕ,
      Qs = [s + 1, x s + 1, d + 5 * m - 1, d + 5 * m - 1 + 2, d + 3 * m].toFinset := ⟨_, rfl⟩
  have hQsm : ∀ v, v ∈ Qs ↔ v = s + 1 ∨ v = x s + 1 ∨ v = d + 5 * m - 1 ∨
      v = d + 5 * m - 1 + 2 ∨ v = d + 3 * m := by
    intro v
    simp only [hQsd, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  have hP : ∀ i, d ≤ i → i < d + m → i ≠ s → d + 3 * m + 1 ≤ P i ∧ P i + 1 ≤ d + 5 * m - 2 := by
    intro i h1 h2 his
    rw [hPd]
    split_ifs <;> omega
  have hPinj : ∀ i j, d ≤ i → i < d + m → i ≠ s → d ≤ j → j < d + m → j ≠ s → i ≠ j →
      P i ≠ P j ∧ P i ≠ P j + 1 ∧ P i + 1 ≠ P j := by
    intro i j h1 h2 h3 h4 h5 h6 hij
    rw [hPd, hPd]
    split_ifs <;> omega
  have hdss := hdis s hs1 hs2
  have hsum_s := hsum s hs1 hs2
  have hxs := hsl s 1 hs1 hs2 (by omega)
  simp only [slot1] at hxs
  have hqs : Quints n Qs 1 := by
    rw [hQsd]
    exact quint_ab (a := s + 1) (b := x s + 1) (c := d + 3 * m) (p := d + 5 * m - 1) (k := 2)
      (by omega) (by omega) (by omega) (by omega)
      (nodup5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)) (by omega) (by omega)
  have hq := quints_biUnion (n := n) (I := (Ico d (d + m)).erase s) (Q := Q)
    (fun i hi => by
      rw [hQd]
      rw [mem_erase, mem_Ico] at hi
      have s0 := hlow i 0 hi.2.1 hi.2.2 (by omega) hi.1
      have s1 := hlow i 1 hi.2.1 hi.2.2 (by omega) hi.1
      have s2 := hlow i 2 hi.2.1 hi.2.2 (by omega) hi.1
      have t1 := hsl i 1 hi.2.1 hi.2.2 (by omega)
      simp only [slot0, slot1, slot2] at s0 s1 s2 t1
      have h2 := hdis i hi.2.1 hi.2.2
      have h3 := hsum i hi.2.1 hi.2.2
      have h5 := hP i hi.2.1 hi.2.2 hi.1
      exact quint_ab (a := i + 1) (b := x i + 1) (c := y i + 1) (p := P i) (k := 1)
        (by omega) le_rfl (by omega) (by omega)
        (nodup5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)) (by omega) (by omega))
    (fun i hi j hj hij v h1 h2 => by
      rw [mem_erase, mem_Ico] at hi hj
      have e := hPinj i j hi.2.1 hi.2.2 hi.1 hj.2.1 hj.2.2 hj.1 hij
      have f := hP i hi.2.1 hi.2.2 hi.1
      have g := hP j hj.2.1 hj.2.2 hj.1
      rw [hQd, mem_Q5] at h1 h2
      rcases h1 with ⟨a, ha, h1⟩ | h1 | h1 <;> rcases h2 with ⟨b, hb, h2⟩ | h2 | h2
      · exact hij (key i j a b hi.2.1 hi.2.2 hj.2.1 hj.2.2 ha hb (by omega)).1
      all_goals first
        | (have := hlow i a hi.2.1 hi.2.2 ha hi.1; omega)
        | (have := hlow j b hj.2.1 hj.2.2 hb hj.1; omega)
        | omega)
    (fun i hi v hv => by
      rw [mem_erase, mem_Ico] at hi
      have f := hP i hi.2.1 hi.2.2 hi.1
      rw [hQd, mem_Q5] at hv
      rcases hv with ⟨a, ha, hv⟩ | hv | hv
      · have := hsl i a hi.2.1 hi.2.2 ha; omega
      all_goals omega)
  rw [card_erase_of_mem (mem_Ico.2 ⟨hs1, hs2⟩), Nat.card_Ico, Nat.add_sub_cancel_left] at hq
  refine quints_union' hqs hq (fun v => ?_) ?_ ?_ ?_ (by omega)
  · rw [mem_insert, mem_Icc, mem_biUnion]
    constructor
    · intro hv
      by_cases hlo : v ≤ d + 3 * m
      · by_cases htop : v = d + 3 * m
        · exact Or.inl ((hQsm v).2 (by omega))
        · obtain ⟨i, h1, h2, h3⟩ := (hmem (v - 1)).1 ((hT' _).2 ⟨by omega, by omega, by omega⟩)
          by_cases his : i = s
          · subst his
            exact Or.inl ((hQsm v).2 (by omega))
          · refine Or.inr ⟨i, mem_erase.2 ⟨his, mem_Ico.2 ⟨h1, h2⟩⟩, ?_⟩
            rw [hQd]
            simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
            omega
      · by_cases hhi : v ≤ d + 5 * m - 2
        · -- a consecutive pair: index `d + j`, skipping `s`
          by_cases hlt : d + (v - (d + 3 * m + 1)) / 2 < s
          · refine Or.inr ⟨d + (v - (d + 3 * m + 1)) / 2, mem_erase.2 ⟨by omega,
              mem_Ico.2 ⟨by omega, by omega⟩⟩, ?_⟩
            rw [hQd]
            simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
            rw [hPd, if_pos hlt]
            omega
          · refine Or.inr ⟨d + (v - (d + 3 * m + 1)) / 2 + 1, mem_erase.2 ⟨by omega,
              mem_Ico.2 ⟨by omega, by omega⟩⟩, ?_⟩
            rw [hQd]
            simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
            rw [hPd, if_neg (show ¬ (d + (v - (d + 3 * m + 1)) / 2 + 1 < s) by omega)]
            omega
        · exact Or.inl ((hQsm v).2 (by omega))
    · rintro (hv | ⟨i, hi, hv⟩)
      · rw [hQsm] at hv
        omega
      · rw [mem_erase, mem_Ico] at hi
        have f := hP i hi.2.1 hi.2.2 hi.1
        rw [hQd, mem_Q5] at hv
        rcases hv with ⟨a, ha, hv⟩ | hv | hv
        · have := hlow i a hi.2.1 hi.2.2 ha hi.1; have := hsl i a hi.2.1 hi.2.2 ha; omega
        all_goals omega
  · intro v h1 h2
    obtain ⟨i, hi, hv⟩ := mem_biUnion.1 h2
    rw [mem_erase, mem_Ico] at hi
    have f := hP i hi.2.1 hi.2.2 hi.1
    rw [hQd, mem_Q5] at hv
    rw [hQsm] at h1
    rcases hv with ⟨a, ha, hv⟩ | hv | hv
    · have hl := hlow i a hi.2.1 hi.2.2 ha hi.1
      rcases h1 with h1 | h1 | h1
      · exact hi.1 (key i s a 0 hi.2.1 hi.2.2 hs1 hs2 ha (by omega) (by rw [slot0]; omega)).1
      · exact hi.1 (key i s a 1 hi.2.1 hi.2.2 hs1 hs2 ha (by omega) (by rw [slot1]; omega)).1
      · omega
    all_goals omega
  · intro v hv
    rw [hQsm] at hv
    omega
  · intro v hv
    obtain ⟨i, hi, hv⟩ := mem_biUnion.1 hv
    rw [mem_erase, mem_Ico] at hi
    have f := hP i hi.2.1 hi.2.2 hi.1
    rw [hQd, mem_Q5] at hv
    rcases hv with ⟨a, ha, hv⟩ | hv | hv
    · have := hlow i a hi.2.1 hi.2.2 ha hi.1; omega
    all_goals omega

end KS5
end Alspach
