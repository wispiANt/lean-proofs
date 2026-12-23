module

public import ArStar.Defs

@[expose] public section

/-! Basic facts on `c(m)`. -/

namespace ArStar

open Finset

variable {m : ℕ}

lemma free_neg {φ : ZMod m → ℕ} (h : ¬ HasRainbowZeroSum φ) {x : ZMod m} (hx : x ≠ 0) :
    φ (-x) = φ x := by
  by_contra hne
  refine h ⟨2, ![x, -x], by norm_num, ?_, ?_, by simp⟩
  · intro i; fin_cases i <;> simpa using hx
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

lemma free_triple {φ : ZMod m → ℕ} (h : ¬ HasRainbowZeroSum φ) {x y : ZMod m} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x + y ≠ 0) : φ x = φ y ∨ φ (x + y) = φ x ∨ φ (x + y) = φ y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hn := free_neg h hxy
  refine h ⟨3, ![x, y, -(x + y)], by norm_num, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using hx
    · simpa using hy
    · show -(x + y) ≠ 0
      exact neg_ne_zero.2 hxy
  · have e2 : φ ((![x, y, -(x + y)] : Fin 3 → ZMod m) 2) = φ (x + y) := hn
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | exact absurd hij h1
      | exact absurd hij.symm h1
      | (rw [neg_add_rev, add_comm] at hn; first
          | exact absurd (hij.trans (by rw [← hn]; ring_nf)) h2.symm
          | skip)
      | skip
    all_goals
      have hn' : φ (-y + -x) = φ (x + y) := by rw [← hn]; congr 1; ring
      first
      | exact absurd (hn'.symm.trans hij) h2
      | exact absurd (hn'.symm.trans hij) h3
      | exact absurd (hn'.symm.trans hij.symm) h2
      | exact absurd (hn'.symm.trans hij.symm) h3
  · simp [Fin.sum_univ_three]

/-- Pairs and triples suffice (Remark 4.5 of the paper). -/
lemma free_of_triples {φ : ZMod m → ℕ} (hn : ∀ x : ZMod m, x ≠ 0 → φ (-x) = φ x)
    (ht : ∀ x y : ZMod m, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      φ x = φ y ∨ φ (x + y) = φ x ∨ φ (x + y) = φ y) : ¬ HasRainbowZeroSum φ := by
  have key : ∀ l : List (ZMod m), l ≠ [] → (∀ x ∈ l, x ≠ 0) → (l.map φ).Nodup →
      l.sum ≠ 0 ∧ φ l.sum ∈ l.map φ := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x l ih =>
      intro _ h0 hnd
      by_cases hl : l = []
      · subst hl; simpa using h0 x (by simp)
      · rw [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨hs, hm⟩ := ih hl (fun y hy => h0 y (by simp [hy])) hnd.2
        have hx := h0 x (by simp)
        have hne : φ x ≠ φ l.sum := fun h => hnd.1 (h ▸ hm)
        have hs' : x + l.sum ≠ 0 := by
          intro h
          have : x = -l.sum := eq_neg_of_add_eq_zero_left h
          exact hne (by rw [this, hn _ hs])
        refine ⟨by simpa using hs', ?_⟩
        rw [List.sum_cons, List.map_cons]
        rcases ht x l.sum hx hs hs' with h | h | h
        · exact absurd h hne
        · rw [h]; simp
        · rw [h]; exact List.mem_cons_of_mem _ hm
  rintro ⟨t, x, ht0, hx, hinj, hsum⟩
  have := key (List.ofFn x) (by simp; omega) (by simpa [List.mem_ofFn] using hx)
    (by rw [List.map_ofFn]; exact List.nodup_ofFn.2 hinj)
  exact this.1 (by rw [List.sum_ofFn]; exact hsum)

lemma cZ_bddAbove (hm : 0 < m) :
    BddAbove {n | ∃ φ : ZMod m → ℕ, ¬ HasRainbowZeroSum φ ∧ (φ '' {x | x ≠ 0}).ncard = n} := by
  haveI : NeZero m := ⟨hm.ne'⟩
  refine ⟨m, ?_⟩
  rintro n ⟨φ, -, rfl⟩
  calc (φ '' {x | x ≠ 0}).ncard ≤ ({x : ZMod m | x ≠ 0}).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ (Set.univ : Set (ZMod m)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = m := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]

lemma le_cZ (hm : 0 < m) {φ : ZMod m → ℕ} (h : ¬ HasRainbowZeroSum φ) :
    (φ '' {x | x ≠ 0}).ncard ≤ cZ m := le_csSup (cZ_bddAbove hm) ⟨φ, h, rfl⟩

lemma exists_cZ (hm : 0 < m) :
    ∃ φ : ZMod m → ℕ, ¬ HasRainbowZeroSum φ ∧ (φ '' {x | x ≠ 0}).ncard = cZ m := by
  have hne : {n | ∃ φ : ZMod m → ℕ, ¬ HasRainbowZeroSum φ ∧
      (φ '' {x | x ≠ 0}).ncard = n}.Nonempty :=
    ⟨_, fun _ => 0, free_of_triples (fun _ _ => rfl) (fun _ _ _ _ _ => Or.inl rfl), rfl⟩
  exact Nat.sSup_mem hne (cZ_bddAbove hm)

/-- Representatives `1..m/2` see every colour. -/
lemma image_subset (hm : 0 < m) {φ : ZMod m → ℕ} (h : ¬ HasRainbowZeroSum φ) :
    φ '' {x | x ≠ 0} ⊆ ((Icc 1 (m / 2)).image fun k : ℕ => φ (k : ZMod m) : Finset ℕ) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ≠ 0 := hx
  have hv : x.val ≠ 0 := by simpa [ZMod.val_eq_zero] using hx'
  have hlt := x.val_lt
  have hcast : ((x.val : ℕ) : ZMod m) = x := ZMod.natCast_zmod_val x
  rw [coe_image]
  by_cases hle : x.val ≤ m / 2
  · exact ⟨x.val, by simp; omega, by simp only [hcast]⟩
  · refine ⟨m - x.val, by simp; omega, ?_⟩
    have : ((m - x.val : ℕ) : ZMod m) = -x := by
      rw [Nat.cast_sub hlt.le, hcast]; simp
    simp only [this]; exact free_neg h hx'

lemma cZ_le_half (hm : 0 < m) : cZ m ≤ m / 2 := by
  obtain ⟨φ, h, hc⟩ := exists_cZ hm
  rw [← hc]
  calc _ ≤ (((Icc 1 (m / 2)).image fun k : ℕ => φ (k : ZMod m) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard (image_subset hm h) (Finset.finite_toSet _)
    _ ≤ _ := by rw [Set.ncard_coe_finset]; exact card_image_le.trans (by simp)

lemma cast_ne_zero' {k : ℕ} (h0 : 0 < k) (hk : k < m) : (k : ZMod m) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

lemma cZ_le_half_sub (hm : 6 ≤ m) : cZ m ≤ m / 2 - 1 := by
  obtain ⟨φ, h, hc⟩ := exists_cZ (by omega : 0 < m)
  rw [← hc]
  have key : ∀ p q : ℕ, p ∈ Icc 1 (m / 2) → q ∈ Icc 1 (m / 2) → p ≠ q →
      φ (p : ZMod m) = φ (q : ZMod m) → (φ '' {x | x ≠ 0}).ncard ≤ m / 2 - 1 := by
    intro p q hp hq hpq he
    have hsub : φ '' {x | x ≠ 0} ⊆
        (((Icc 1 (m / 2)).erase q).image fun k : ℕ => φ (k : ZMod m) : Finset ℕ) := by
      refine (image_subset (by omega) h).trans ?_
      intro i hi
      simp only [coe_image, Set.mem_image, mem_coe] at hi ⊢
      obtain ⟨k, hk, rfl⟩ := hi
      by_cases hkq : k = q
      · exact ⟨p, mem_erase.2 ⟨hpq, hp⟩, by rw [he, hkq]⟩
      · exact ⟨k, mem_erase.2 ⟨hkq, hk⟩, rfl⟩
    calc _ ≤ ((((Icc 1 (m / 2)).erase q).image fun k : ℕ => φ (k : ZMod m) : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ ≤ _ := by
          rw [Set.ncard_coe_finset]
          exact card_image_le.trans (by rw [card_erase_of_mem hq]; simp)
  have h1 : ((1 : ℕ) : ZMod m) ≠ 0 := cast_ne_zero' (by norm_num) (by omega)
  have h2 : ((2 : ℕ) : ZMod m) ≠ 0 := cast_ne_zero' (by norm_num) (by omega)
  have h3 : ((3 : ℕ) : ZMod m) ≠ 0 := cast_ne_zero' (by norm_num) (by omega)
  have e : ((1 : ℕ) : ZMod m) + ((2 : ℕ) : ZMod m) = ((3 : ℕ) : ZMod m) := by push_cast; ring
  have m1 : 1 ∈ Icc 1 (m / 2) := by simp; omega
  have m2 : 2 ∈ Icc 1 (m / 2) := by simp; omega
  have m3 : 3 ∈ Icc 1 (m / 2) := by simp; omega
  have := free_triple h h1 h2 (by rw [e]; exact h3)
  rw [e] at this
  rcases this with t | t | t
  · exact key 1 2 m1 m2 (by norm_num) t
  · exact key 3 1 m3 m1 (by norm_num) t
  · exact key 3 2 m3 m2 (by norm_num) t

end ArStar
