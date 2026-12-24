module

public import LargeN.Interfaces

@[expose] public section

/-! # 7.4, removing the defects -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} {adj : V → V → Prop}

lemma cov_single {T : Finset V} {x y : V} : Cov {T} x y ↔ x ≠ y ∧ x ∈ T ∧ y ∈ T := by
  simp [Cov]

/-- A triple without used pairs can be added to a packing. -/
lemma add_pack (h : IsTour adj) {A T : Finset V} {U : V → V → Prop} {D : Finset (Finset V)}
    (hD : IsPack adj A D) (hU : ∀ x y, Cov D x y → ¬ U x y) (hTA : T ⊆ A) (hT : Tr adj T)
    (hu : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (U x y ∨ Cov D x y)) :
    IsPack adj A (D ∪ {T}) ∧ #(D ∪ {T}) = #D + 1 ∧ ∀ x y, Cov (D ∪ {T}) x y → ¬ U x y := by
  have h1 : IsPack adj A {T} := by
    refine ⟨fun T' h' => ?_, fun T' h' T'' h'' n => ?_⟩
    · rw [mem_singleton.1 h']; exact ⟨hTA, hT⟩
    · exact absurd ((mem_singleton.1 h').trans (mem_singleton.1 h'').symm) n
  have h2 := hD.union h h1 fun x y a b => by
    obtain ⟨n, hx, hy⟩ := cov_single.1 b
    exact hu x hx y hy n (Or.inr a)
  refine ⟨h2.1, by simpa using h2.2, fun x y a b => ?_⟩
  rcases cov_union.1 a with a | a
  · exact hU x y a b
  · obtain ⟨n, hx, hy⟩ := cov_single.1 a
    exact hu x hx y hy n (Or.inl b)

/-- Adding a triple raises a degree by at most two, and only on the triple. -/
lemma add_deg {A T : Finset V} (hT : #T = 3) (D : Finset (Finset V)) (v : V) :
    degIn A (Cov (D ∪ {T})) v ≤ degIn A (Cov D) v + if v ∈ T then 2 else 0 := by
  unfold degIn
  split_ifs with hv
  · rw [show 2 = #(T.erase v) by rw [card_erase_of_mem hv, hT]]
    refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
    simp only [mem_filter, cov_union, cov_single, mem_union, mem_erase] at *
    tauto
  · refine card_le_card fun u hu => ?_
    simp only [mem_filter, cov_union, cov_single] at *
    tauto

/-- Change of a count of unused pairs when the pairs of `T` become used. -/
lemma add_count {A T : Finset V} {W W' : V → V → Prop} (hTA : T ⊆ A)
    (hu : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ W x y)
    (hW : ∀ x y, W' x y ↔ W x y ∨ (x ≠ y ∧ x ∈ T ∧ y ∈ T)) (q : V × V → Prop)
    [DecidablePred q] :
    #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ W p.1 p.2 ∧ q p} =
      #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ W' p.1 p.2 ∧ q p} + #{p ∈ T.offDiag | q p} := by
  rw [← card_union_of_disjoint]
  · congr 1; ext ⟨x, y⟩
    simp only [mem_filter, mem_union, mem_offDiag, mem_product, hW]
    have := hu x; have := hu y
    have := @hTA x; have := @hTA y
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> by_cases n : x = y <;> simp_all
  · rw [disjoint_left]; rintro ⟨x, y⟩ a b
    simp only [mem_filter, mem_offDiag, hW] at a b
    tauto

/-- Change of the excess, for general sets of used pairs. -/
lemma add_exc' {A T : Finset V} {W W' : V → V → Prop} (c : V → Fin 3) (hTA : T ⊆ A)
    (hu : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ W x y)
    (hW : ∀ x y, W' x y ↔ W x y ∨ (x ≠ y ∧ x ∈ T ∧ y ∈ T)) :
    exc A c W = exc A c W' +
      (#{p ∈ T.offDiag | c p.1 ≠ c p.2} - 2 * #{p ∈ T.offDiag | c p.1 = c p.2} : ℤ) := by
  have h1 := add_count hTA hu hW fun p => c p.1 ≠ c p.2
  have h2 := add_count hTA hu hW fun p => c p.1 = c p.2
  unfold exc
  rw [h1, h2]; push_cast; ring

/-- Change of the excess. -/
lemma add_exc {A T : Finset V} {U : V → V → Prop} {D : Finset (Finset V)} (c : V → Fin 3)
    (hTA : T ⊆ A) (hu : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (U x y ∨ Cov D x y)) :
    exc A c (fun x y => U x y ∨ Cov D x y) =
      exc A c (fun x y => U x y ∨ Cov (D ∪ {T}) x y) +
      (#{p ∈ T.offDiag | c p.1 ≠ c p.2} - 2 * #{p ∈ T.offDiag | c p.1 = c p.2} : ℤ) :=
  add_exc' c hTA hu fun x y => by rw [cov_union, cov_single, or_assoc]

/-- A cross triple lowers `exc` by `6`. -/
lemma add_exc_cross {A T : Finset V} {U : V → V → Prop} {D : Finset (Finset V)} (c : V → Fin 3)
    (hTA : T ⊆ A) (hT : #T = 3) (hu : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (U x y ∨ Cov D x y))
    (hc : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x ≠ c y) :
    exc A c (fun x y => U x y ∨ Cov D x y) =
      exc A c (fun x y => U x y ∨ Cov (D ∪ {T}) x y) + 6 := by
  rw [add_exc c hTA hu, filter_true_of_mem, filter_false_of_mem, offDiag_card, hT]
  · simp
  all_goals
    intro p hp; obtain ⟨a, b, n⟩ := mem_offDiag.1 hp; exact hc _ a _ b n

/-- An internal triple raises `exc` by `12`. -/
lemma add_exc_int {A T : Finset V} {U : V → V → Prop} {D : Finset (Finset V)} (c : V → Fin 3)
    (hTA : T ⊆ A) (hT : #T = 3) (hu : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (U x y ∨ Cov D x y))
    (hc : ∀ x ∈ T, ∀ y ∈ T, c x = c y) :
    exc A c (fun x y => U x y ∨ Cov (D ∪ {T}) x y) =
      exc A c (fun x y => U x y ∨ Cov D x y) + 12 := by
  rw [add_exc c hTA hu, filter_false_of_mem, filter_true_of_mem, offDiag_card, hT]
  · simp
  · intro p hp; obtain ⟨a, b, n⟩ := mem_offDiag.1 hp; exact hc _ a _ b
  · intro p hp; obtain ⟨a, b, n⟩ := mem_offDiag.1 hp; exact not_not.2 (hc _ a _ b)

lemma cov_empty (x y : V) : ¬ Cov ∅ x y := by simp [Cov]

lemma or_cov_empty (U : V → V → Prop) : (fun x y => U x y ∨ Cov ∅ x y) = U := by
  ext x y; simp [cov_empty]

lemma pack_empty (A : Finset V) : IsPack adj A ∅ := by simp [IsPack]

/-- Markov's inequality for counts. -/
lemma markov {A : Finset V} {f : V → ℕ} {a : ℝ} :
    #{v ∈ A | a ≤ f v} * a ≤ ((∑ v ∈ A, f v : ℕ) : ℝ) := by
  push_cast
  calc #{v ∈ A | a ≤ f v} * a = ∑ v ∈ A with a ≤ f v, a := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ A with a ≤ f v, (f v : ℝ) := sum_le_sum fun v hv => (mem_filter.1 hv).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

/-- Defects of `P` at `v`. -/
def defIn (P : Finset (V × V)) (v : V) : ℕ := #{p ∈ P | p.1 = v ∨ p.2 = v}

lemma defIn_le (h : IsTour adj) {A : Finset V} {c : V → Fin 3} {P : Finset (V × V)}
    (hP : P ⊆ defects adj A c) (v : V) : defIn P v ≤ defAt adj A c v := by
  refine card_le_card_of_injOn (fun p => if p.1 = v then p.2 else p.1) ?_ ?_
  · rintro ⟨x, y⟩ hp
    have hp := mem_filter.1 (mem_coe.1 hp)
    have := hP hp.1
    simp only [defects, mem_filter, mem_product] at this
    simp only [coe_filter, Set.mem_setOf_eq]
    split_ifs with e
    · subst e; exact ⟨this.1.2, Or.inl this.2⟩
    · have e2 : y = v := hp.2.resolve_left e
      subst e2; exact ⟨this.1.1, Or.inr this.2⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' e
    have hp := mem_filter.1 (mem_coe.1 hp)
    have hp' := mem_filter.1 (mem_coe.1 hp')
    have a := (mem_filter.1 (hP hp.1)).2.2
    have a' := (mem_filter.1 (hP hp'.1)).2.2
    have := h.asymm a
    simp only at *
    split_ifs at e with e1 e2 e2
    · simp_all
    · have := hp'.2.resolve_left e2; simp_all
    · have := hp.2.resolve_left e1; simp_all
    · have := hp'.2.resolve_left e2; have := hp.2.resolve_left e1; simp_all

/-- The third vertex for one defect. -/
lemma third {A : Finset V} {c : V → Fin 3} {W : V → V → Prop} {t : V → ℕ} {a : ℝ} {x y : V}
    (i : Fin 3) (hx : c x ≠ i) (hy : c y ≠ i)
    (hc : (#{v ∈ A | a ≤ t v} + degIn A W x + degIn A W y + defAt adj A c x + defAt adj A c y : ℝ)
      < #{v ∈ A | c v = i}) :
    ∃ z ∈ A, c z = i ∧ (t z : ℝ) < a ∧ ¬ W x z ∧ ¬ W y z ∧
      ¬ (c z = c x + 1 ∧ adj z x) ∧ ¬ (c y = c z + 1 ∧ adj y z) := by
  by_contra hn
  push Not at hn
  have : {v ∈ A | c v = i} ⊆ {v ∈ A | a ≤ t v} ∪ {u ∈ A | u ≠ x ∧ W x u} ∪
      {u ∈ A | u ≠ y ∧ W y u} ∪
      {u ∈ A | (c x = c u + 1 ∧ adj x u) ∨ (c u = c x + 1 ∧ adj u x)} ∪
      {u ∈ A | (c y = c u + 1 ∧ adj y u) ∨ (c u = c y + 1 ∧ adj u y)} := by
    intro z hz
    obtain ⟨hz, e⟩ := mem_filter.1 hz
    have n1 : z ≠ x := by rintro rfl; exact hx e
    have n2 : z ≠ y := by rintro rfl; exact hy e
    have := hn z hz e
    simp only [mem_union, mem_filter, hz, true_and]
    by_cases b1 : a ≤ t z
    · tauto
    have := this (not_le.1 b1)
    tauto
  have := (card_le_card this).trans (card_union_le _ _)
  have h2 := card_union_le ({v ∈ A | a ≤ t v} ∪ {u ∈ A | u ≠ x ∧ W x u} ∪
      {u ∈ A | u ≠ y ∧ W y u})
      {u ∈ A | (c x = c u + 1 ∧ adj x u) ∨ (c u = c x + 1 ∧ adj u x)}
  have h3 := card_union_le ({v ∈ A | a ≤ t v} ∪ {u ∈ A | u ≠ x ∧ W x u})
      {u ∈ A | u ≠ y ∧ W y u}
  have h4 := card_union_le {v ∈ A | a ≤ t v} {u ∈ A | u ≠ x ∧ W x u}
  have h5 : #{v ∈ A | c v = i} ≤ #{v ∈ A | a ≤ t v} + degIn A W x + degIn A W y +
      defAt adj A c x + defAt adj A c y := by
    unfold degIn defAt; omega
  have h6 : (#{v ∈ A | c v = i} : ℝ) ≤ #{v ∈ A | a ≤ t v} + degIn A W x + degIn A W y +
      defAt adj A c x + defAt adj A c y := by exact_mod_cast h5
  linarith

lemma degIn_or (A : Finset V) (U W : V → V → Prop) (v : V) :
    degIn A (fun x y => U x y ∨ W x y) v ≤ degIn A U v + degIn A W v := by
  unfold degIn
  refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_union] at *; tauto

/-- Invariant after treating the defects of `P`; `t` counts third vertices. -/
def DInv (adj : V → V → Prop) (A : Finset V) (c : V → Fin 3) (U : V → V → Prop) (a : ℝ)
    (P : Finset (V × V)) (D : Finset (Finset V)) (t : V → ℕ) : Prop :=
  IsPack adj A D ∧ (∀ x y, Cov D x y → ¬ U x y) ∧
    (∀ v ∈ A, degIn A (Cov D) v ≤ 2 * defIn P v + 2 * t v) ∧ (∀ v, (t v : ℝ) ≤ a + 1) ∧
    ∑ v ∈ A, t v ≤ #P ∧ (∀ p ∈ P, U p.1 p.2 ∨ Cov D p.1 p.2) ∧
    exc A c (fun x y => U x y ∨ Cov D x y) ≤ exc A c U ∧
    exc A c U ≤ exc A c (fun x y => U x y ∨ Cov D x y) + 6 * #P

lemma defIn_insert {P : Finset (V × V)} {p : V × V} (hp : p ∉ P) (v : V) :
    defIn (insert p P) v = defIn P v + if p.1 = v ∨ p.2 = v then 1 else 0 := by
  unfold defIn; rw [filter_insert]
  split_ifs with e
  · rw [card_insert_of_notMem fun x => hp (mem_filter.1 x).1]
  · rfl

/-- The greedy step. -/
lemma dstep (h : IsTour adj) {A : Finset V} {c : V → Fin 3} {U : V → V → Prop} {a : ℝ}
    {P : Finset (V × V)} {D : Finset (Finset V)} {t : V → ℕ} (hs : ∀ x y, U x y → U y x)
    (hI : DInv adj A c U a P D t) {x y : V} (hp : (x, y) ∉ P) (hd : (x, y) ∈ defects adj A c)
    (hc : ¬ (U x y ∨ Cov D x y) → ∃ z ∈ A, c z = c y + 2 ∧ (t z : ℝ) < a ∧
      ¬ (U x z ∨ Cov D x z) ∧ ¬ (U y z ∨ Cov D y z) ∧
      ¬ (c z = c x + 1 ∧ adj z x) ∧ ¬ (c y = c z + 1 ∧ adj y z)) :
    ∃ D t, DInv adj A c U a (insert (x, y) P) D t := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hI
  have hP : #(insert (x, y) P) = #P + 1 := card_insert_of_notMem hp
  by_cases hu : U x y ∨ Cov D x y
  · refine ⟨D, t, i1, i2, fun v hv => ?_, i4, by omega, ?_, i7, by rw [hP]; push_cast; linarith⟩
    · have := i3 v hv; rw [defIn_insert hp]; omega
    · intro p hp'
      rcases mem_insert.1 hp' with rfl | q
      · exact hu
      · exact i6 p q
  obtain ⟨z, hz, cz, tz, u1, u2, o1, o2⟩ := hc hu
  simp only [defects, mem_filter, mem_product] at hd
  obtain ⟨⟨hx, hy⟩, cx, xy⟩ := hd
  have nxz : c x ≠ c z := by rw [cx, cz]; generalize c y = j; revert j; decide
  have nyz : c y ≠ c z := by rw [cz]; generalize c y = j; revert j; decide
  have nxy : c x ≠ c y := by rw [cx]; generalize c y = j; revert j; decide
  have e1 : c z = c x + 1 := by rw [cx, cz]; generalize c y = j; revert j; decide
  have e2 : c y = c z + 1 := by rw [cz]; generalize c y = j; revert j; decide
  have xz : adj x z := h.of_not (fun e => nxz (e ▸ rfl)) fun e => o1 ⟨e1, e⟩
  have zy : adj z y := h.of_not (fun e => nyz (e ▸ rfl)) fun e => o2 ⟨e2, e⟩
  have hT : Tr adj {x, z, y} := ⟨x, z, y, xz, zy, xy, rfl⟩
  have hT3 := h.card_tr hT
  have hTA : ({x, z, y} : Finset V) ⊆ A := by
    intro v; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
  have sy : ∀ u v, U u v ∨ Cov D u v → U v u ∨ Cov D v u := fun u v =>
    Or.imp (hs u v) Cov.symm
  have hu' : ∀ u ∈ ({x, z, y} : Finset V), ∀ v ∈ ({x, z, y} : Finset V), u ≠ v →
      ¬ (U u v ∨ Cov D u v) := by
    intro u a v b n
    simp only [mem_insert, mem_singleton] at a b
    rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;>
      first | exact absurd rfl n | assumption | exact fun e => by have := sy _ _ e; contradiction
  have hc' : ∀ u ∈ ({x, z, y} : Finset V), ∀ v ∈ ({x, z, y} : Finset V), u ≠ v → c u ≠ c v := by
    intro u a v b n
    simp only [mem_insert, mem_singleton] at a b
    rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;>
      first | exact absurd rfl n | assumption | exact Ne.symm (by assumption)
  obtain ⟨j1, -, j3⟩ := add_pack h i1 i2 hTA hT hu'
  have j4 := add_exc_cross c hTA hT3 hu' hc'
  refine ⟨D ∪ {{x, z, y}}, fun v => t v + if v = z then 1 else 0, j1, j3, fun v hv => ?_,
    fun v => ?_, ?_, ?_, by linarith, by rw [hP]; push_cast; linarith⟩
  · have a1 := i3 v hv
    have a2 := add_deg (A := A) hT3 D v
    rw [defIn_insert hp]
    simp only [mem_insert, mem_singleton] at a2
    by_cases b1 : v = x
    · subst b1; simp at a2 ⊢; omega
    by_cases b2 : v = y
    · subst b2; simp at a2 ⊢; omega
    by_cases b3 : v = z
    · subst b3; simp at a2 ⊢; omega
    simp [b1, b2, b3] at a2 ⊢; omega
  · dsimp only; split_ifs with e
    · subst e; push_cast; linarith
    · simpa using i4 v
  · rw [sum_add_distrib, hP]; simp [hz, i5]
  · intro p hp'
    rcases mem_insert.1 hp' with rfl | q
    · exact Or.inr (cov_union.2 (Or.inr (cov_single.2 ⟨h.ne xy, by simp, by simp⟩)))
    · exact (i6 p q).imp_right fun e => cov_union.2 (Or.inl e)

/-- Large `n` in terms of `η`. -/
lemma big_n {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10 ^ 9) {n : ℕ} (hn : ⌈10 / η ^ 2⌉₊ ≤ n) :
    10 ≤ η ^ 2 * n ∧ 10 ^ 9 ≤ η * n ∧ η * n ≤ n / 10 ^ 9 := by
  have a := (div_le_iff₀ (by positivity)).1 (Nat.ceil_le.1 hn)
  have b : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have d : η ^ 2 * n ≤ 1 / 10 ^ 9 * (η * n) := by
    rw [pow_two, mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have e := mul_le_mul_of_nonneg_right h1 b
  exact ⟨by linarith, by linarith, by linarith⟩

lemma dcount {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10 ^ 9) (h : IsTour adj) {A : Finset V}
    {c : V → Fin 3} {U : V → V → Prop} {P : Finset (V × V)} {D : Finset (Finset V)} {t : V → ℕ}
    (hn : ⌈10 / η ^ 2⌉₊ ≤ #A) (hC : CoreOK η adj A c)
    (hU : ∀ v ∈ A, (degIn A U v : ℝ) ≤ η * #A) (hP : P ⊆ defects adj A c)
    (hI : DInv adj A c U (η * #A) P D t) :
    (∀ v ∈ A, (degIn A (Cov D) v : ℝ) ≤ 9 * η * #A) ∧
      (#{v ∈ A | η * #A ≤ t v} : ℝ) ≤ η * #A ∧ ∀ i, (#A : ℝ) / 4 ≤ #{v ∈ A | c v = i} := by
  obtain ⟨-, -, i3, i4, i5, -⟩ := hI
  obtain ⟨b1, b2, b3⟩ := big_n h0 h1 hn
  obtain ⟨c1, c2, c3⟩ := hC
  refine ⟨fun v hv => ?_, ?_, fun i => ?_⟩
  · have a1 : (degIn A (Cov D) v : ℝ) ≤ 2 * defAt adj A c v + 2 * t v := by
      exact_mod_cast (i3 v hv).trans (by have := defIn_le h hP v; omega)
    linarith [i4 v, c3 v hv]
  · have a1 := markov (A := A) (f := t) (a := η * #A)
    have a2 : ((∑ v ∈ A, t v : ℕ) : ℝ) ≤ #(defects adj A c) := by
      exact_mod_cast i5.trans (card_le_card hP)
    have a3 : η ^ 3 * #A ^ 2 / 400 ≤ (η * #A) * (η * #A) := by
      have : 0 ≤ (η * #A) ^ 2 := by positivity
      nlinarith
    exact le_of_mul_le_mul_right (by linarith) (by linarith : 0 < η * #A)
  · have a1 := (abs_le.1 (c1 i)).1
    have : η ^ 2 * #A ≤ η * #A := by
      rw [pow_two, mul_assoc]; exact mul_le_of_le_one_left (by positivity) (by linarith)
    linarith

/-- 7.4, defects. -/
theorem defect {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10 ^ 9) : DefectStmt η := by
  refine ⟨⌈10 / η ^ 2⌉₊, fun V adj A c U h hs hn hC hU => ?_⟩
  obtain ⟨b1, b2, b3⟩ := big_n h0 h1 hn
  have key : ∀ P ⊆ defects adj A c, ∃ D t, DInv adj A c U (η * #A) P D t := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨∅, fun _ => 0, pack_empty A, fun x y e => absurd e (cov_empty x y), fun v _ => ?_,
        fun v => ?_, by simp, by simp, by rw [or_cov_empty], by rw [or_cov_empty]; simp⟩
      · simp [degIn, cov_empty]
      · push_cast; linarith
    | insert p P hp ih =>
      intro hP
      obtain ⟨x, y⟩ := p
      have hP' := (subset_insert _ _).trans hP
      have hd := hP (mem_insert_self _ _)
      obtain ⟨D, t, hI⟩ := ih hP'
      refine dstep h hs hI hp hd fun _ => ?_
      obtain ⟨d1, d2, d3⟩ := dcount h0 h1 h hn hC hU hP' hI
      simp only [defects, mem_filter, mem_product] at hd
      obtain ⟨⟨hx, hy⟩, cx, xy⟩ := hd
      have hW : ∀ v ∈ A, (degIn A (fun x y => U x y ∨ Cov D x y) v : ℝ) ≤ 10 * (η * #A) := by
        intro v hv
        have : (degIn A (fun x y => U x y ∨ Cov D x y) v : ℝ) ≤ degIn A U v + degIn A (Cov D) v := by
          exact_mod_cast degIn_or A U (Cov D) v
        linarith [d1 v hv, hU v hv]
      refine third (W := fun x y => U x y ∨ Cov D x y) (c y + 2) ?_ ?_ ?_
      · rw [cx]; generalize c y = j; revert j; decide
      · generalize c y = j; revert j; decide
      · linarith [hW x hx, hW y hy, d3 (c y + 2), hC.2.2 x hx, hC.2.2 y hy]
  obtain ⟨D, t, hI⟩ := key _ Subset.rfl
  exact ⟨D, hI.1, hI.2.1, (dcount h0 h1 h hn hC hU Subset.rfl hI).1, hI.2.2.2.2.2.1,
    hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2⟩

end LargeN
