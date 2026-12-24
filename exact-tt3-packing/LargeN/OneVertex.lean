module

public import LargeN.Interfaces

@[expose] public section

/-!
# Packing through one exceptional vertex (Section 7.2)

A matching is a set `M` of ordered pairs whose entries are all distinct.
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-! ## Matchings as sets of pairs -/

/-- The pairs in `M` are pairwise disjoint. -/
def OVM (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, p.1 ≠ p.2) ∧ ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.2

/-- The vertices of a matching. -/
def ovs (M : Finset (V × V)) : Finset V := M.image Prod.fst ∪ M.image Prod.snd

lemma mem_ovs {M : Finset (V × V)} {x : V} : x ∈ ovs M ↔ ∃ p ∈ M, x = p.1 ∨ x = p.2 := by
  simp only [ovs, mem_union, mem_image]
  constructor
  · rintro (⟨p, h, e⟩ | ⟨p, h, e⟩)
    · exact ⟨p, h, Or.inl e.symm⟩
    · exact ⟨p, h, Or.inr e.symm⟩
  · rintro ⟨p, h, e | e⟩
    · exact Or.inl ⟨p, h, e.symm⟩
    · exact Or.inr ⟨p, h, e.symm⟩

lemma OVM.empty : OVM (∅ : Finset (V × V)) := ⟨by simp, by simp⟩

lemma OVM.subset {M M' : Finset (V × V)} (h : OVM M) (s : M' ⊆ M) : OVM M' :=
  ⟨fun p hp => h.1 p (s hp), fun p hp q hq => h.2 p (s hp) q (s hq)⟩

lemma ovs_union (M M' : Finset (V × V)) : ovs (M ∪ M') = ovs M ∪ ovs M' := by
  ext x; simp only [mem_union, mem_ovs]
  constructor
  · rintro ⟨p, h | h, e⟩
    · exact Or.inl ⟨p, h, e⟩
    · exact Or.inr ⟨p, h, e⟩
  · rintro (⟨p, h, e⟩ | ⟨p, h, e⟩)
    · exact ⟨p, Or.inl h, e⟩
    · exact ⟨p, Or.inr h, e⟩

lemma OVM.card_ovs {M : Finset (V × V)} (h : OVM M) : #(ovs M) = 2 * #M := by
  rw [ovs, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, two_mul]
  · intro p hp q hq e; by_contra n; exact (h.2 p hp q hq n).2.2 e
  · intro p hp q hq e; by_contra n; exact (h.2 p hp q hq n).1 e
  · rw [disjoint_left]; intro x hx hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨q, hq, e⟩ := mem_image.1 hy
    by_cases n : p = q
    · subst n; exact h.1 p hp e.symm
    · exact (h.2 p hp q hq n).2.1 e.symm

/-- Matchings on disjoint vertex sets can be joined. -/
lemma OVM.union {M M' : Finset (V × V)} (h : OVM M) (h' : OVM M')
    (d : Disjoint (ovs M) (ovs M')) : OVM (M ∪ M') := by
  have k : ∀ p ∈ M, ∀ q ∈ M', p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.2 ∧ p.2 ≠ q.1 := by
    intro p hp q hq
    have a1 := disjoint_left.1 d (mem_ovs.2 ⟨p, hp, Or.inl rfl⟩)
    have a2 := disjoint_left.1 d (mem_ovs.2 ⟨p, hp, Or.inr rfl⟩)
    have b1 := mem_ovs.2 ⟨q, hq, Or.inl rfl⟩
    have b2 := mem_ovs.2 ⟨q, hq, Or.inr rfl⟩
    exact ⟨fun e => a1 (e ▸ b1), fun e => a1 (e ▸ b2), fun e => a2 (e ▸ b2), fun e => a2 (e ▸ b1)⟩
  refine ⟨fun p hp => ?_, fun p hp q hq n => ?_⟩
  · rcases mem_union.1 hp with a | a
    · exact h.1 p a
    · exact h'.1 p a
  · rcases mem_union.1 hp with a | a <;> rcases mem_union.1 hq with b | b
    · exact h.2 p a q b n
    · have := k p a q b; exact ⟨this.1, this.2.1, this.2.2.1⟩
    · have := k q b p a; exact ⟨this.1.symm, this.2.2.2.symm, this.2.2.1.symm⟩
    · exact h'.2 p a q b n

lemma ovs_insert (M : Finset (V × V)) (x y : V) :
    ovs (insert (x, y) M) = insert x (insert y (ovs M)) := by
  ext z; simp [ovs]; tauto

lemma OVM.insert {M : Finset (V × V)} (h : OVM M) {x y : V} (n : x ≠ y) (hx : x ∉ ovs M)
    (hy : y ∉ ovs M) : OVM (insert (x, y) M) ∧ #(insert (x, y) M) = #M + 1 := by
  constructor
  · rw [insert_eq]
    refine OVM.union ⟨by simpa using n, by simp⟩ h ?_
    rw [disjoint_left]; intro z hz
    obtain ⟨p, hp, e⟩ := mem_ovs.1 hz
    rw [mem_singleton] at hp; subst hp
    rcases e with rfl | rfl <;> assumption
  · exact card_insert_of_notMem fun e => hx (mem_ovs.2 ⟨_, e, Or.inl rfl⟩)

/-- A vertex of a removed pair is free. -/
lemma OVM.erase {M : Finset (V × V)} (h : OVM M) {p : V × V} (hp : p ∈ M) :
    p.1 ∉ ovs (M.erase p) ∧ p.2 ∉ ovs (M.erase p) := by
  constructor <;> intro hc <;> obtain ⟨q, hq, e⟩ := mem_ovs.1 hc <;>
    obtain ⟨n, hq⟩ := mem_erase.1 hq
  · have := h.2 p hp q hq n.symm; tauto
  · have := h.2 p hp q hq n.symm; have := h.2 q hq p hp n; rcases e with e | e
    · exact this.2.1 e.symm
    · tauto

/-! ## Almost perfect matchings in dense graphs -/

/-- Rotation: replace the pair `p` by the pairs `x p.1` and `y p.2`. -/
lemma ov_rotate {M : Finset (V × V)} (h : OVM M) {p : V × V} (hp : p ∈ M) {x y : V} (n : x ≠ y)
    (hx : x ∉ ovs M) (hy : y ∉ ovs M) :
    OVM (insert (x, p.1) (insert (y, p.2) (M.erase p))) ∧
      #(insert (x, p.1) (insert (y, p.2) (M.erase p))) = #M + 1 := by
  have s : ovs (M.erase p) ⊆ ovs M := fun z hz => by
    obtain ⟨q, hq, e⟩ := mem_ovs.1 hz; exact mem_ovs.2 ⟨q, mem_of_mem_erase hq, e⟩
  have p1 := mem_ovs.2 ⟨p, hp, Or.inl rfl⟩
  have p2 := mem_ovs.2 ⟨p, hp, Or.inr rfl⟩
  obtain ⟨a, b⟩ := (h.subset (erase_subset p M)).insert (x := y) (y := p.2)
    (fun e => hy (e ▸ p2)) (fun e => hy (s e)) (h.erase hp).2
  obtain ⟨a', b'⟩ := a.insert (x := x) (y := p.1) (fun e => hx (e ▸ p1))
    (by
      rw [ovs_insert]; simp only [mem_insert, not_or]
      exact ⟨n, fun e => hx (e ▸ p2), fun e => hx (s e)⟩)
    (by
      rw [ovs_insert]; simp only [mem_insert, not_or]
      exact ⟨fun e => hy (e ▸ p1), h.1 p hp, (h.erase hp).1⟩)
  refine ⟨a', ?_⟩
  rw [b', b, card_erase_of_mem hp]
  have := card_pos.2 ⟨p, hp⟩; omega

/-- A graph on `Y` with few non-edges has a matching missing at most one vertex. -/
lemma ov_dense (Y : Finset V) (G : V → V → Prop) (hG : ∀ x y, G x y → G y x) (k : ℕ)
    (hd : ∀ v ∈ Y, #{u ∈ Y | u ≠ v ∧ ¬ G v u} ≤ k) (hY : Y = ∅ ∨ 2 * k + 1 ≤ #Y) :
    ∃ M, OVM M ∧ (∀ p ∈ M, p.1 ∈ Y ∧ p.2 ∈ Y ∧ G p.1 p.2) ∧ #Y ≤ 2 * #M + 1 := by
  rcases hY with rfl | hY
  · exact ⟨∅, OVM.empty, by simp, by simp⟩
  let F := (Y ×ˢ Y).powerset.filter fun M => OVM M ∧ ∀ p ∈ M, G p.1 p.2
  have hF : ∀ M, M ∈ F ↔ OVM M ∧ ∀ p ∈ M, p.1 ∈ Y ∧ p.2 ∈ Y ∧ G p.1 p.2 := by
    intro M
    simp only [F, mem_filter, mem_powerset, subset_iff, mem_product]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨b, fun p hp => ⟨(a hp).1, (a hp).2, c p hp⟩⟩
    · rintro ⟨b, c⟩
      exact ⟨fun p hp => ⟨(c p hp).1, (c p hp).2.1⟩, b, fun p hp => (c p hp).2.2⟩
  obtain ⟨M, hM, mx⟩ := exists_max_image F card ⟨∅, (hF _).2 ⟨OVM.empty, by simp⟩⟩
  obtain ⟨o, g⟩ := (hF M).1 hM
  refine ⟨M, o, g, ?_⟩
  by_contra hc
  have sub : ovs M ⊆ Y := fun z hz => by
    obtain ⟨p, hp, e | e⟩ := mem_ovs.1 hz
    · exact e ▸ (g p hp).1
    · exact e ▸ (g p hp).2.1
  have c1 : #(Y \ ovs M) + 2 * #M = #Y := by
    rw [← o.card_ovs]; exact card_sdiff_add_card_eq_card sub
  obtain ⟨x, hx, y, hy, n⟩ := one_lt_card.1 (show 1 < #(Y \ ovs M) by omega)
  rw [mem_sdiff] at hx hy
  -- neighbours are matched
  have nb : ∀ x ∈ Y, x ∉ ovs M →
      #Y ≤ #{p ∈ M | G x p.1} + #{p ∈ M | G x p.2} + k + 1 := by
    intro x hxY hxM
    have s : Y ⊆ insert x ({u ∈ Y | u ≠ x ∧ ¬ G x u} ∪
        ({p ∈ M | G x p.1}.image Prod.fst ∪ {p ∈ M | G x p.2}.image Prod.snd)) := by
      intro u hu
      by_cases e : u = x
      · simp [e]
      by_cases a : G x u
      · by_cases b : u ∈ ovs M
        · obtain ⟨p, hp, rfl | rfl⟩ := mem_ovs.1 b
          · refine mem_insert_of_mem (mem_union_right _ (mem_union_left _ ?_))
            exact mem_image_of_mem _ (mem_filter.2 ⟨hp, a⟩)
          · refine mem_insert_of_mem (mem_union_right _ (mem_union_right _ ?_))
            exact mem_image_of_mem _ (mem_filter.2 ⟨hp, a⟩)
        · exfalso
          obtain ⟨o', c'⟩ := o.insert (Ne.symm e) hxM b
          have := mx _ ((hF _).2 ⟨o', fun p hp => by
            rcases mem_insert.1 hp with rfl | hp
            · exact ⟨hxY, hu, a⟩
            · exact g p hp⟩)
          omega
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨hu, e, a⟩))
    have h1 := card_le_card s
    have h2 := card_insert_le x ({u ∈ Y | u ≠ x ∧ ¬ G x u} ∪
        ({p ∈ M | G x p.1}.image Prod.fst ∪ {p ∈ M | G x p.2}.image Prod.snd))
    have h3 := card_union_le {u ∈ Y | u ≠ x ∧ ¬ G x u}
        ({p ∈ M | G x p.1}.image Prod.fst ∪ {p ∈ M | G x p.2}.image Prod.snd)
    have h4 := card_union_le ({p ∈ M | G x p.1}.image Prod.fst) ({p ∈ M | G x p.2}.image Prod.snd)
    have h5 := card_image_le (s := {p ∈ M | G x p.1}) (f := Prod.fst)
    have h6 := card_image_le (s := {p ∈ M | G x p.2}) (f := Prod.snd)
    have h7 := hd x hxY
    omega
  -- no rotation
  have ro : ∀ x ∈ Y, x ∉ ovs M → ∀ y ∈ Y, y ∉ ovs M → x ≠ y →
      #{p ∈ M | G x p.1} + #{p ∈ M | G y p.2} ≤ #M := by
    intro x hxY hxM y hyY hyM n
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · rw [disjoint_left]; intro p a b
      obtain ⟨hp, a⟩ := mem_filter.1 a
      have b := (mem_filter.1 b).2
      obtain ⟨o', c'⟩ := ov_rotate o hp n hxM hyM
      have := mx _ ((hF _).2 ⟨o', fun q hq => by
        rcases mem_insert.1 hq with rfl | hq
        · exact ⟨hxY, (g p hp).1, a⟩
        rcases mem_insert.1 hq with rfl | hq
        · exact ⟨hyY, (g p hp).2.1, b⟩
        · exact g q (mem_of_mem_erase hq)⟩)
      omega
  have a1 := nb x hx.1 hx.2
  have a2 := nb y hy.1 hy.2
  have a3 := ro x hx.1 hx.2 y hy.1 hy.2 n
  have a4 := ro y hy.1 hy.2 x hx.1 hx.2 n.symm
  omega

/-! ## Greedy realisation of quotas -/

/-- Greedy choice of disjoint pairs with prescribed numbers between cells. -/
lemma ov_greedy {K : Type} [Fintype K] [DecidableEq K] (A Z : Finset V) (cell : V → K) (q : K → K → ℕ)
    (R : V → V → Prop) (hR : ∀ x, ¬ R x x) (s z : ℕ) (hZ : #Z ≤ z)
    (h1 : ∀ I J, 0 < q I J → ∑ L, (q I L + q L I) + s + z ≤ #{v ∈ A | cell v = I})
    (h2 : ∀ I J, 0 < q I J → ∑ L, (q J L + q L J) + s + z ≤ #{v ∈ A | cell v = J})
    (h3 : ∀ I J, 0 < q I J → ∀ X ⊆ {v ∈ A | cell v = I}, ∀ Y ⊆ {v ∈ A | cell v = J},
      s ≤ #X → s ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, R x y) (m : ℕ) (hm : m ≤ ∑ I, ∑ J, q I J) :
    ∃ M, OVM M ∧ #M = m ∧ (∀ p ∈ M, p.1 ∈ A \ Z ∧ p.2 ∈ A \ Z ∧ R p.1 p.2) ∧
      ∀ I J, #{p ∈ M | cell p.1 = I ∧ cell p.2 = J} ≤ q I J := by
  induction m with
  | zero => exact ⟨∅, OVM.empty, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨M, o, cM, g, f⟩ := ih (by omega)
    have tot : #M = ∑ I, ∑ J, #{p ∈ M | cell p.1 = I ∧ cell p.2 = J} := by
      rw [card_eq_sum_card_fiberwise (f := fun p => cell p.1) (t := univ) (by simp)]
      refine sum_congr rfl fun I _ => ?_
      rw [card_eq_sum_card_fiberwise (f := fun p => cell p.2) (t := univ) (by simp)]
      exact sum_congr rfl fun J _ => by rw [filter_filter]
    obtain ⟨I, J, hq⟩ : ∃ I J, #{p ∈ M | cell p.1 = I ∧ cell p.2 = J} < q I J := by
      by_contra hc; push Not at hc
      have : ∑ I, ∑ J, q I J ≤ #M := by
        rw [tot]; exact sum_le_sum fun I _ => sum_le_sum fun J _ => hc I J
      omega
    -- free vertices in a cell
    have fr : ∀ I, ∑ L, (q I L + q L I) + s + z ≤ #{v ∈ A | cell v = I} →
        s ≤ #({v ∈ A | cell v = I} \ (Z ∪ ovs M)) := by
      intro I hI
      have a1 : #{p ∈ M | cell p.1 = I} ≤ ∑ L, q I L := by
        rw [card_eq_sum_card_fiberwise (f := fun p => cell p.2) (t := univ) (by simp)]
        exact sum_le_sum fun J _ => by rw [filter_filter]; exact f I J
      have a2 : #{p ∈ M | cell p.2 = I} ≤ ∑ L, q L I := by
        rw [card_eq_sum_card_fiberwise (f := fun p => cell p.1) (t := univ) (by simp)]
        refine sum_le_sum fun J _ => ?_
        rw [filter_filter]; simpa only [and_comm] using f J I
      have s1 : {v ∈ A | cell v = I} ⊆ ({v ∈ A | cell v = I} \ (Z ∪ ovs M)) ∪ (Z ∪
          ({p ∈ M | cell p.1 = I}.image Prod.fst ∪ {p ∈ M | cell p.2 = I}.image Prod.snd)) := by
        intro v hv
        by_cases a : v ∈ Z
        · simp [a]
        by_cases b : v ∈ ovs M
        · have hv' := (mem_filter.1 hv).2
          obtain ⟨p, hp, rfl | rfl⟩ := mem_ovs.1 b
          · exact mem_union_right _ (mem_union_right _ (mem_union_left _
              (mem_image_of_mem _ (mem_filter.2 ⟨hp, hv'⟩))))
          · exact mem_union_right _ (mem_union_right _ (mem_union_right _
              (mem_image_of_mem _ (mem_filter.2 ⟨hp, hv'⟩))))
        · exact mem_union_left _ (mem_sdiff.2 ⟨hv, by simp [a, b]⟩)
      have b1 := (card_le_card s1).trans (card_union_le _ _)
      have b2 := card_union_le Z
        ({p ∈ M | cell p.1 = I}.image Prod.fst ∪ {p ∈ M | cell p.2 = I}.image Prod.snd)
      have b3 := card_union_le ({p ∈ M | cell p.1 = I}.image Prod.fst)
        ({p ∈ M | cell p.2 = I}.image Prod.snd)
      have b4 := card_image_le (s := {p ∈ M | cell p.1 = I}) (f := Prod.fst)
      have b5 := card_image_le (s := {p ∈ M | cell p.2 = I}) (f := Prod.snd)
      rw [sum_add_distrib] at hI
      omega
    have q0 : 0 < q I J := by omega
    obtain ⟨x, hx, y, hy, r⟩ := h3 I J q0 _ sdiff_subset _ sdiff_subset
      (fr I (h1 I J q0)) (fr J (h2 I J q0))
    simp only [mem_sdiff, mem_filter, mem_union, not_or] at hx hy
    obtain ⟨o', c'⟩ := o.insert (fun e => hR y (by rwa [e] at r)) hx.2.2 hy.2.2
    refine ⟨_, o', by omega, fun p hp => ?_, fun I' J' => ?_⟩
    · rcases mem_insert.1 hp with rfl | hp
      · exact ⟨mem_sdiff.2 ⟨hx.1.1, hx.2.1⟩, mem_sdiff.2 ⟨hy.1.1, hy.2.1⟩, r⟩
      · exact g p hp
    · rw [filter_insert]
      split_ifs with e
      · obtain ⟨e1, e2⟩ := e
        have : #{p ∈ M | cell p.1 = I' ∧ cell p.2 = J'} < q I' J' := by
          rw [← e1, ← e2]; simp only [hx.1.2, hy.1.2]; exact hq
        exact (card_insert_le _ _).trans this
      · exact f I' J'

/-! ## From a matching to triples -/

section Fin

variable {adj : V → V → Prop} {A : Finset V} {c : V → Fin 3} {U : V → V → Prop} {w : V}

/-- `M` is a matching in `A` by unused pairs that form triples with `w`. -/
def OVG (adj : V → V → Prop) (A : Finset V) (U : V → V → Prop) (w : V)
    (M : Finset (V × V)) : Prop :=
  OVM M ∧ ∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ A ∧ ¬ U p.1 p.2 ∧ Tr adj {w, p.1, p.2}

/-- Turn an almost perfect matching into triples at `w`. -/
lemma ov_finish (hU : ∀ x y, U x y → U y x) (hw : w ∉ A) {M Mc : Finset (V × V)}
    (hM : OVG adj A U w M) (hs : Mc ⊆ M) (hc : ∀ p ∈ Mc, c p.1 ≠ c p.2) (h2 : #A ≤ 2 * #M + 2) :
    ∃ D : Finset (Finset V), IsPack adj (insert w A) D ∧ (∀ T ∈ D, w ∈ T) ∧
      (∀ x ∈ A, ∀ y ∈ A, Cov D x y → ¬ U x y) ∧ (∀ v ∈ A, degIn A (Cov D) v ≤ 1) ∧
      #{v ∈ A | ¬ Cov D w v} ≤ 2 ∧
      2 * #Mc ≤ #{p ∈ A ×ˢ A | Cov D p.1 p.2 ∧ c p.1 ≠ c p.2} := by
  obtain ⟨o, g⟩ := hM
  let D : Finset (Finset V) := M.image fun p => {w, p.1, p.2}
  have nw : ∀ x ∈ A, x ≠ w := fun x hx e => hw (e ▸ hx)
  have cov : ∀ x ∈ A, ∀ y ∈ A, Cov D x y → (x, y) ∈ M ∨ (y, x) ∈ M := by
    rintro x hx y hy ⟨n, T, hT, a, b⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hT
    simp only [mem_insert, mem_singleton, nw x hx, nw y hy, false_or] at a b
    rcases a with rfl | rfl <;> rcases b with rfl | rfl
    · exact absurd rfl n
    · exact Or.inl hp
    · exact Or.inr hp
    · exact absurd rfl n
  have cov' : ∀ p ∈ M, Cov D p.1 p.2 := fun p hp =>
    ⟨o.1 p hp, _, mem_image_of_mem _ hp, by simp, by simp⟩
  have sub : ovs M ⊆ A := fun z hz => by
    obtain ⟨p, hp, e | e⟩ := mem_ovs.1 hz
    · exact e ▸ (g p hp).1
    · exact e ▸ (g p hp).2.1
  refine ⟨D, ⟨fun T hT => ?_, fun T hT T' hT' n => ?_⟩, fun T hT => ?_, fun x hx y hy h => ?_,
    fun v hv => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hT
    refine ⟨fun z hz => ?_, (g p hp).2.2.2⟩
    simp only [mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (g p hp).1
    · exact Or.inr (g p hp).2.1
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hT
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hT'
    have n' : p ≠ q := fun e => n (by rw [e])
    have a := o.2 p hp q hq n'
    have b := o.2 q hq p hp n'.symm
    refine (card_le_card (t := {w}) fun z hz => ?_).trans (card_singleton w).le
    simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
    obtain ⟨rfl | rfl | rfl, h | h | h⟩ := hz <;> first
      | rfl
      | exact h
      | exact absurd h a.1
      | exact absurd h a.2.1
      | exact absurd h a.2.2
      | exact absurd h.symm b.2.1
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hT; simp
  · rcases cov x hx y hy h with e | e
    · exact (g _ e).2.2.1
    · exact fun u => (g _ e).2.2.1 (hU _ _ u)
  · refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨haA, na, ha⟩ := mem_filter.1 ha
    obtain ⟨hbA, nb, hb⟩ := mem_filter.1 hb
    by_contra nab
    rcases cov v hv a haA ha with e | e <;> rcases cov v hv b hbA hb with e' | e'
    · exact (o.2 _ e _ e' (fun h => nab (Prod.ext_iff.1 h).2)).1 rfl
    · exact (o.2 _ e _ e' (fun h => nb (Prod.ext_iff.1 h).1.symm)).2.1 rfl
    · exact (o.2 _ e' _ e (fun h => na (Prod.ext_iff.1 h).1.symm)).2.1 rfl
    · exact (o.2 _ e _ e' (fun h => nab (Prod.ext_iff.1 h).1)).2.2 rfl
  · have : {v ∈ A | ¬ Cov D w v} ⊆ A \ ovs M := by
      intro v hv
      obtain ⟨hv, h⟩ := mem_filter.1 hv
      refine mem_sdiff.2 ⟨hv, fun e => h ?_⟩
      obtain ⟨p, hp, e⟩ := mem_ovs.1 e
      refine ⟨(nw v hv).symm, _, mem_image_of_mem _ hp, by simp, ?_⟩
      rcases e with rfl | rfl <;> simp
    have a := card_le_card this
    have b := card_sdiff_add_card_eq_card sub
    rw [o.card_ovs] at b; omega
  · have oc := o.subset hs
    have : Mc ∪ Mc.image Prod.swap ⊆ {p ∈ A ×ˢ A | Cov D p.1 p.2 ∧ c p.1 ≠ c p.2} := by
      intro p hp
      rcases mem_union.1 hp with h | h
      · exact mem_filter.2 ⟨mem_product.2 ⟨(g p (hs h)).1, (g p (hs h)).2.1⟩, cov' p (hs h), hc p h⟩
      · obtain ⟨p', h', rfl⟩ := mem_image.1 h
        exact mem_filter.2 ⟨mem_product.2 ⟨(g p' (hs h')).2.1, (g p' (hs h')).1⟩,
          (cov' p' (hs h')).symm, (hc p' h').symm⟩
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_union_of_disjoint, card_image_of_injective _ Prod.swap_injective, two_mul]
    rw [disjoint_left]; rintro p a b
    obtain ⟨q, hq, rfl⟩ := mem_image.1 b
    by_cases e : q.swap = q
    · exact oc.1 q hq (Prod.ext_iff.1 e).2
    · exact (oc.2 _ a _ hq e).2.1 rfl

lemma OVG.union {M M' : Finset (V × V)} (h : OVG adj A U w M) (h' : OVG adj A U w M')
    (d : Disjoint (ovs M) (ovs M')) : OVG adj A U w (M ∪ M') :=
  ⟨h.1.union h'.1 d, fun p hp => (mem_union.1 hp).elim (h.2 p) (h'.2 p)⟩

/-- Free vertices of one sign. -/
def ovY (adj : V → V → Prop) (A : Finset V) (w : V) (M : Finset (V × V)) (b : Prop) : Finset V :=
  {v ∈ A | v ∉ ovs M ∧ (adj w v ↔ b)}

lemma mem_ovY {M : Finset (V × V)} {b : Prop} {v : V} :
    v ∈ ovY adj A w M b ↔ v ∈ A ∧ v ∉ ovs M ∧ (adj w v ↔ b) := by simp [ovY]

lemma ov_side (hT : IsTour adj) (hU : ∀ x y, U x y → U y x) (hw : w ∉ A) {k : ℕ}
    (hd : ∀ v ∈ A, degIn A U v ≤ k) (M : Finset (V × V)) (b : Prop)
    (hY : ovY adj A w M b = ∅ ∨ 2 * k + 1 ≤ #(ovY adj A w M b)) :
    ∃ M', OVG adj A U w M' ∧ ovs M' ⊆ ovY adj A w M b ∧ #(ovY adj A w M b) ≤ 2 * #M' + 1 := by
  obtain ⟨M', o, g, e⟩ := ov_dense (ovY adj A w M b) (fun x y => ¬ U x y)
    (fun x y h h' => h (hU _ _ h')) k (fun v hv => by
      refine le_trans (card_le_card fun u hu => ?_) (hd v (mem_ovY.1 hv).1)
      simp only [mem_filter, not_not] at hu ⊢
      exact ⟨(mem_ovY.1 hu.1).1, hu.2⟩) hY
  refine ⟨M', ⟨o, fun p hp => ?_⟩, fun z hz => ?_, e⟩
  · obtain ⟨a, a', n⟩ := g p hp
    obtain ⟨a1, -, a2⟩ := mem_ovY.1 a
    obtain ⟨b1, -, b2⟩ := mem_ovY.1 a'
    refine ⟨a1, b1, n, ?_⟩
    by_cases hb : b
    · exact hT.tr_out (a2.2 hb) (b2.2 hb) (o.1 p hp)
    · exact hT.tr_in (hT.of_not (fun e => hw (e ▸ a1)) fun e => hb (a2.1 e))
        (hT.of_not (fun e => hw (e ▸ b1)) fun e => hb (b2.1 e)) (o.1 p hp)
  · obtain ⟨p, hp, h | h⟩ := mem_ovs.1 hz
    · exact h ▸ (g p hp).1
    · exact h ▸ (g p hp).2.1

/-- Complete a matching inside the two signs. -/
lemma ov_complete (hT : IsTour adj) (hU : ∀ x y, U x y → U y x) (hw : w ∉ A) {k : ℕ}
    (hd : ∀ v ∈ A, degIn A U v ≤ k) {M : Finset (V × V)} (hM : OVG adj A U w M)
    (hY : ∀ b, ovY adj A w M b = ∅ ∨ 2 * k + 1 ≤ #(ovY adj A w M b)) :
    ∃ M', M ⊆ M' ∧ OVG adj A U w M' ∧ #A ≤ 2 * #M' + 2 := by
  obtain ⟨M1, g1, s1, e1⟩ := ov_side hT hU hw hd M True (hY _)
  obtain ⟨M2, g2, s2, e2⟩ := ov_side hT hU hw hd M False (hY _)
  have d1 : Disjoint (ovs M) (ovs M1) := disjoint_left.2 fun x a b =>
    (mem_ovY.1 (s1 b)).2.1 a
  have d2 : Disjoint (ovs (M ∪ M1)) (ovs M2) := by
    rw [ovs_union]
    refine disjoint_left.2 fun x a b => ?_
    have b := (mem_ovY.1 (s2 b)).2
    rcases mem_union.1 a with a | a
    · exact b.1 a
    · exact b.2.1 ((mem_ovY.1 (s1 a)).2.2.2 trivial)
  have g := (hM.union g1 d1).union g2 d2
  refine ⟨_, subset_union_left.trans subset_union_left, g, ?_⟩
  have c : #A ≤ #(ovs M) + (#(ovY adj A w M True) + #(ovY adj A w M False)) := by
    refine le_trans (card_le_card (t := ovs M ∪ (ovY adj A w M True ∪ ovY adj A w M False)) ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    intro v hv
    simp only [mem_union, mem_ovY, hv, true_and, iff_true, iff_false]
    tauto
  have c' := g.1.card_ovs
  rw [ovs_union, card_union_of_disjoint d2, ovs_union, card_union_of_disjoint d1,
    hM.1.card_ovs, g1.1.card_ovs, g2.1.card_ovs] at c'
  rw [hM.1.card_ovs] at c
  omega

end Fin

/-! ## Choosing the pairs -/

section Main

variable {adj : V → V → Prop} {A : Finset V} {c : V → Fin 3} {U : V → V → Prop} {w : V}

/-- The cell of a vertex: its class and its sign. -/
def ovCell (adj : V → V → Prop) (c : V → Fin 3) (w v : V) : Fin 3 × Bool := (c v, decide (adj w v))

/-- Allowed pairs of cells. -/
def ovAl (I J : Fin 3 × Bool) : Bool :=
  I.1 != J.1 && !(I.2 && !J.2 && J.1 == I.1 + 1) && !(J.2 && !I.2 && I.1 == J.1 + 1)

lemma ovAl_card : ∑ I, ∑ J, (if ovAl I J then 1 else 0) = 18 := by decide

/-- A pair with both signs forms a triple if its arc has the right direction. -/
lemma ov_tr_cross (hT : IsTour adj) {x y : V} (hx : adj w x) (hy : adj y w) (n : x ≠ y)
    (h : ¬ adj x y) : Tr adj {w, x, y} :=
  ⟨y, w, x, hy, hx, hT.of_not n h, by ext; simp; tauto⟩

lemma ov_in (hT : IsTour adj) (hw : w ∉ A) {x : V} (hx : x ∈ A) (h : ¬ adj w x) : adj x w :=
  hT.of_not (fun e => hw (e ▸ hx)) h

/-- Allowed non-defect pairs form triples. -/
lemma ov_good (hT : IsTour adj) (hw : w ∉ A) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (ha : ovAl (ovCell adj c w x) (ovCell adj c w y) = true)
    (h1 : ¬ (c x = c y + 1 ∧ adj x y)) (h2 : ¬ (c y = c x + 1 ∧ adj y x)) :
    Tr adj {w, x, y} := by
  have f3 : ∀ a b : Fin 3, a ≠ b → a = b + 1 ∨ b = a + 1 := by decide
  simp only [ovAl, ovCell, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq, beq_eq_false_iff_ne] at ha
  obtain ⟨⟨a, b⟩, d⟩ := ha
  have n : x ≠ y := fun e => a (by rw [e])
  have := f3 _ _ a
  by_cases sx : adj w x <;> by_cases sy : adj w y
  · exact hT.tr_out sx sy n
  · exact ov_tr_cross hT sx (ov_in hT hw hy sy) n (by tauto)
  · rw [pair_comm]; exact ov_tr_cross hT sy (ov_in hT hw hx sx) n.symm (by tauto)
  · exact hT.tr_in (ov_in hT hw hx sx) (ov_in hT hw hy sy) n

/-- Two large sets in allowed cells contain a usable pair. -/
lemma ov_box (hT : IsTour adj) (hw : w ∉ A) {k : ℕ} (hd : ∀ v ∈ A, degIn A U v ≤ k)
    {I J : Fin 3 × Bool} (ha : ovAl I J = true) {X Y : Finset V}
    (hX : X ⊆ {v ∈ A | ovCell adj c w v = I}) (hY : Y ⊆ {v ∈ A | ovCell adj c w v = J})
    (h : #A * k + 2 * #(defects adj A c) < #X * #Y) :
    ∃ x ∈ X, ∃ y ∈ Y, c x ≠ c y ∧ ¬ U x y ∧ Tr adj {w, x, y} := by
  by_contra hc; push Not at hc
  have s : X ×ˢ Y ⊆ (A.biUnion fun v => {u ∈ A | u ≠ v ∧ U v u}.image (Prod.mk v)) ∪
      (defects adj A c ∪ (defects adj A c).image Prod.swap) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := mem_product.1 hp
    obtain ⟨xA, xI⟩ := mem_filter.1 (hX hx)
    obtain ⟨yA, yJ⟩ := mem_filter.1 (hY hy)
    simp only at hx hy xA yA xI yJ
    have n : c x ≠ c y := by
      rw [← xI, ← yJ] at ha
      simp only [ovAl, ovCell, Bool.and_eq_true, bne_iff_ne] at ha
      exact ha.1.1
    by_cases u : U x y
    · refine mem_union_left _ (mem_biUnion.2 ⟨x, xA, mem_image_of_mem _ (mem_filter.2 ⟨yA, ?_, u⟩)⟩)
      exact fun e => n (by rw [e])
    · refine mem_union_right _ ?_
      by_contra hh
      simp only [mem_union, not_or, defects, mem_filter, mem_product, mem_image, not_exists] at hh
      refine hc x hx y hy n u (ov_good (c := c) hT hw xA yA (by rw [xI, yJ]; exact ha) ?_ ?_)
      · exact fun e => hh.1 ⟨⟨xA, yA⟩, e⟩
      · exact fun e => hh.2 (y, x) ⟨⟨⟨yA, xA⟩, e⟩, rfl⟩
  have a1 := (card_le_card s).trans (card_union_le _ _)
  have a2 := card_union_le (defects adj A c) ((defects adj A c).image Prod.swap)
  have a3 := card_image_le (s := defects adj A c) (f := Prod.swap)
  have a4 : #(A.biUnion fun v => {u ∈ A | u ≠ v ∧ U v u}.image (Prod.mk v)) ≤ #A * k :=
    card_biUnion_le_card_mul _ _ _ fun v hv => card_image_le.trans (hd v hv)
  rw [card_product] at a1
  omega

/-- Numerical form of the hypotheses, `t = η N`. -/
structure OVNum (adj : V → V → Prop) (A : Finset V) (c : V → Fin 3) (w : V) (k : ℕ) (t : ℝ) :
    Prop where
  t1 : 10 ^ 6 ≤ t
  t2 : 10 ^ 9 * t ≤ #A
  t3 : 10 ^ 9 * (k : ℝ) ≤ t
  size : ∀ i, |(#{v ∈ A | c v = i} : ℝ) - #A / 3| ≤ t / 10 ^ 9
  bad : (#A * k + 2 * #(defects adj A c) : ℝ) ≤ 0.0015 * t ^ 2
  loc : ∀ v ∈ A, (defAt adj A c v : ℝ) ≤ 3 * t
  err : ∀ i, t < err adj A c w i

lemma ovNum {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10 ^ 9) {k : ℕ} (hn : 10 ^ 6 / η ≤ #A)
    (hk : (k : ℝ) ≤ η ^ 2 * #A / 900) (hC : CoreOK η adj A c)
    (he : ∀ i, η * #A < err adj A c w i) : OVNum adj A c w k (η * #A) := by
  obtain ⟨a, b, d⟩ := hC
  have hN : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have ht : 0 ≤ η * #A := by positivity
  have e2 : η * (η * #A) ≤ 1 / 10 ^ 9 * (η * #A) := mul_le_mul_of_nonneg_right h1 ht
  have e3 : η ^ 2 * #A = η * (η * #A) := by ring
  refine ⟨?_, ?_, ?_, fun i => (a i).trans ?_, ?_, fun v hv => (d v hv).trans (by linarith), he⟩
  · rw [div_le_iff₀ h0] at hn; linarith
  · have := mul_le_mul_of_nonneg_right h1 hN; linarith
  · rw [e3] at hk; linarith
  · rw [e3]; linarith
  · have a1 : (#A : ℝ) * k ≤ #A * (η ^ 2 * #A / 900) := mul_le_mul_of_nonneg_left hk hN
    have a3 : #A * (η ^ 2 * #A / 900) = (η * (#A : ℝ)) ^ 2 / 900 := by ring
    have a2 : η ^ 3 * (#A : ℝ) ^ 2 ≤ 1 / 10 ^ 9 * (η * #A) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (η * (#A : ℝ)))
      calc _ = η * (η * (#A : ℝ)) ^ 2 := by ring
        _ ≤ _ := this
    have a4 := sq_nonneg (η * (#A : ℝ))
    rw [a3] at a1
    linarith

/-- The fractional matching between the cells of `A`. -/
lemma ov_frac (hC : CellsStmt) (hT : IsTour adj) (hw : w ∉ A) {k : ℕ} {t : ℝ}
    (h : OVNum adj A c w k t) :
    ∃ f : Fin 3 × Bool → Fin 3 × Bool → ℝ, (∀ I J, 0 ≤ f I J) ∧ (∀ I J, f I J = f J I) ∧
      (∀ I J, ovAl I J = false → f I J = 0) ∧
      (∀ I, ∑ J, f I J ≤ #{v ∈ A | ovCell adj c w v = I}) ∧
      2 * ((#A : ℝ) / 3 + t - t / 10 ^ 9) ≤ ∑ I, ∑ J, f I J := by
  have t1 := h.t1
  have t2 := h.t2
  have sp : ∀ i, (#{v ∈ A | ovCell adj c w v = (i, true)} : ℝ) +
      #{v ∈ A | ovCell adj c w v = (i, false)} = #{v ∈ A | c v = i} := by
    intro i
    rw [← Nat.cast_add, ← card_union_of_disjoint]
    · congr 2; ext v; simp only [ovCell, mem_union, mem_filter, Prod.mk.injEq,
        decide_eq_true_eq, decide_eq_false_iff_not]; tauto
    · rw [disjoint_left]; intro v a b
      have a := (mem_filter.1 a).2; rw [(mem_filter.1 b).2] at a; simp at a
  obtain ⟨f, f0, fs, fc, ff, fp, fm, ft⟩ := hC
    (fun i => #{v ∈ A | ovCell adj c w v = (i, true)})
    (fun i => #{v ∈ A | ovCell adj c w v = (i, false)}) #A (t / 10 ^ 9) t
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (by
      simp only [sp]
      rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := c) (t := univ) (by simp)])
    (by positivity) (by linarith) (by linarith) (by linarith)
    (fun i => by rw [sp]; exact h.size i)
    (fun i => by
      refine (h.err i).le.trans ?_
      rw [← Nat.cast_add, Nat.cast_le]
      refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
      obtain ⟨uA, ⟨a, b⟩ | ⟨a, b⟩⟩ := mem_filter.1 hu
      · refine mem_union_left _ (mem_filter.2 ⟨uA, ?_⟩)
        simp [ovCell, a, hT.asymm b]
      · refine mem_union_right _ (mem_filter.2 ⟨uA, ?_⟩)
        simp [ovCell, a, b])
  refine ⟨f, f0, fs, ?_, ?_, ft⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ hal
    by_cases e : i = j
    · exact fc _ _ e
    · cases a <;> cases b <;> simp [ovAl, e] at hal
      · subst hal; rw [fs]; exact ff _
      · subst hal; exact ff _
  · rintro ⟨i, a⟩
    cases a
    · exact fm i
    · exact fp i

/-- Enough cross pairs outside a small set `Z`. -/
lemma ov_cross (hC : CellsStmt) (hT : IsTour adj) (hw : w ∉ A) {k : ℕ} {t : ℝ}
    (h : OVNum adj A c w k t) (hd : ∀ v ∈ A, degIn A U v ≤ k) (Z : Finset V)
    (hZ : #Z ≤ 8 * (k + 1)) :
    ∃ M, OVG adj A U w M ∧ #M = ⌈(#A : ℝ) / 3⌉₊ + 100 * (k + 1) ∧ Disjoint Z (ovs M) ∧
      ∀ p ∈ M, c p.1 ≠ c p.2 := by
  obtain ⟨f, f0, fs, fa, fc, ft⟩ := ov_frac hC hT hw h
  have t1 := h.t1
  have t3 := h.t3
  have hs1 := Nat.le_ceil (0.04 * t)
  have hs2 := Nat.ceil_lt_add_one (show 0 ≤ 0.04 * t by linarith)
  set s := ⌈0.04 * t⌉₊
  set r := s + 8 * (k + 1) with hr
  let q : Fin 3 × Bool → Fin 3 × Bool → ℕ := fun I J => ⌊f I J / 2⌋₊ - r
  have qs : ∀ I J, q I J = q J I := fun I J => by simp only [q, fs I J]
  have q1 : ∀ I J, (q I J : ℝ) ≤ f I J / 2 := fun I J =>
    (Nat.cast_le.2 (Nat.sub_le _ _)).trans (Nat.floor_le (by have := f0 I J; linarith))
  have q2 : ∀ I J, 0 < q I J → (q I J : ℝ) + r ≤ f I J / 2 := fun I J hq => by
    refine le_trans ?_ (Nat.floor_le (by have := f0 I J; linarith))
    rw [← Nat.cast_add, Nat.cast_le]; simp only [q] at hq ⊢; omega
  have qa : ∀ I J, 0 < q I J → ovAl I J = true := fun I J hq => by
    by_contra e
    have := q2 I J hq
    rw [fa I J (by simpa using e)] at this
    have : (0 : ℝ) < q I J := Nat.cast_pos.2 hq
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  have h1 : ∀ I J, 0 < q I J →
      ∑ L, (q I L + q L I) + s + 8 * (k + 1) ≤ #{v ∈ A | ovCell adj c w v = I} := by
    intro I J hq
    have a : ∑ L, ((q I L : ℝ) + q L I + if L = J then (r : ℝ) else 0) ≤ ∑ L, f I L := by
      refine sum_le_sum fun L _ => ?_
      have b1 := q1 I L
      have b2 := q1 L I
      rw [fs L I] at b2
      split_ifs with e
      · subst e; have := q2 I L hq; linarith
      · linarith
    rw [sum_add_distrib, sum_ite_eq' univ J, if_pos (mem_univ _)] at a
    have b := a.trans (fc I)
    rw [add_assoc, ← hr]
    exact_mod_cast b
  have hm : ⌈(#A : ℝ) / 3⌉₊ + 100 * (k + 1) ≤ ∑ I, ∑ J, q I J := by
    have a : ∑ I, ∑ J, (f I J / 2 - (r + 1) * (if ovAl I J then 1 else 0 : ℕ)) ≤
        ∑ I, ∑ J, (q I J : ℝ) := by
      refine sum_le_sum fun I _ => sum_le_sum fun J _ => ?_
      by_cases e : ovAl I J = true
      · have b := Nat.lt_floor_add_one (f I J / 2)
        have b' : (⌊f I J / 2⌋₊ : ℝ) ≤ q I J + r := by
          rw [← Nat.cast_add, Nat.cast_le]; simp only [q]; omega
        simp only [e, if_true, Nat.cast_one]; linarith
      · rw [fa I J (by simpa using e)]; simp [e]
    simp only [sum_sub_distrib, ← mul_sum, ← sum_div, ← Nat.cast_sum] at a
    rw [ovAl_card] at a
    have b := Nat.ceil_lt_add_one (show 0 ≤ (#A : ℝ) / 3 by positivity)
    have hr' : (r : ℝ) = s + 8 * (k + 1) := by rw [hr]; push_cast; ring
    rw [hr'] at a
    have : ((⌈(#A : ℝ) / 3⌉₊ + 100 * (k + 1) : ℕ) : ℝ) ≤ ((∑ I, ∑ J, q I J : ℕ) : ℝ) := by
      push_cast at a ⊢
      linarith
    exact_mod_cast this
  obtain ⟨M, o, cM, g, -⟩ := ov_greedy A Z (ovCell adj c w) q
    (fun x y => c x ≠ c y ∧ ¬ U x y ∧ Tr adj {w, x, y}) (fun x hx => hx.1 rfl) s (8 * (k + 1)) hZ h1
    (fun I J hq => h1 J I (qs I J ▸ hq))
    (fun I J hq X hX Y hY sX sY => ov_box hT hw hd (qa I J hq) hX hY (by
      refine lt_of_lt_of_le ?_ (Nat.mul_le_mul sX sY)
      have := h.bad
      have : ((#A * k + 2 * #(defects adj A c) : ℕ) : ℝ) < ((s * s : ℕ) : ℝ) := by
        have e1 := mul_le_mul hs1 hs1 (by linarith) (Nat.cast_nonneg s)
        have e2 : 0 < t ^ 2 := by positivity
        have e3 : 0.04 * t * (0.04 * t) = 0.0016 * t ^ 2 := by ring
        rw [e3] at e1
        push_cast; linarith
      exact_mod_cast this)) _ hm
  refine ⟨M, ⟨o, fun p hp => ?_⟩, cM, disjoint_right.2 fun x hx => ?_, fun p hp => (g p hp).2.2.1⟩
  · obtain ⟨a, b, -, d⟩ := g p hp
    exact ⟨(mem_sdiff.1 a).1, (mem_sdiff.1 b).1, d⟩
  · obtain ⟨p, hp, rfl | rfl⟩ := mem_ovs.1 hx
    · exact (mem_sdiff.1 (g p hp).1).2
    · exact (mem_sdiff.1 (g p hp).2.1).2

/-- The vertices of one sign. -/
def ovS (adj : V → V → Prop) (A : Finset V) (w : V) (b : Prop) : Finset V := {v ∈ A | adj w v ↔ b}

lemma mem_ovS {b : Prop} {v : V} : v ∈ ovS adj A w b ↔ v ∈ A ∧ (adj w v ↔ b) := by simp [ovS]

/-- If one sign is rare, its vertices are paired with the other sign. -/
lemma ov_prep (hT : IsTour adj) (hw : w ∉ A) {k : ℕ} {t : ℝ}
    (h : OVNum adj A c w k t) (hd : ∀ v ∈ A, degIn A U v ≤ k) (b : Prop)
    (hS : #(ovS adj A w b) < 4 * (k + 1)) :
    ∃ M, OVG adj A U w M ∧ ovS adj A w b ⊆ ovs M ∧ #M ≤ 4 * (k + 1) := by
  set S := ovS adj A w b with hSd
  let C : V → Finset V := fun x => {y ∈ A | y ∉ S ∧ ¬ U x y ∧ Tr adj {w, x, y}}
  have hC : ∀ x ∈ S, #S ≤ #(C x) := by
    intro x hx
    obtain ⟨xA, xb⟩ := mem_ovS.1 hx
    let j : Fin 3 := if adj w x then c x - 1 else c x + 1
    have hj : j ≠ c x := by
      have : ∀ a : Fin 3, a - 1 ≠ a ∧ a + 1 ≠ a := by decide
      simp only [j]; split_ifs
      · exact (this _).1
      · exact (this _).2
    have s : {v ∈ A | c v = j} ⊆ C x ∪ (S ∪ ({u ∈ A | u ≠ x ∧ U x u} ∪
        {u ∈ A | (c x = c u + 1 ∧ adj x u) ∨ (c u = c x + 1 ∧ adj u x)})) := by
      intro y hy
      obtain ⟨yA, yj⟩ := mem_filter.1 hy
      have n : y ≠ x := fun e => hj (by rw [← yj, e])
      by_cases y1 : y ∈ S
      · exact mem_union_right _ (mem_union_left _ y1)
      by_cases y2 : U x y
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨yA, n, y2⟩)))
      by_cases y3 : (c x = c y + 1 ∧ adj x y) ∨ (c y = c x + 1 ∧ adj y x)
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨yA, y3⟩)))
      refine mem_union_left _ (mem_filter.2 ⟨yA, y1, y2, ?_⟩)
      have y4 : ¬ (adj w y ↔ b) := fun e => y1 (mem_ovS.2 ⟨yA, e⟩)
      by_cases wx : adj w x
      · have e : c x = c y + 1 := by rw [yj]; simp [j, wx]
        exact ov_tr_cross hT wx (ov_in hT hw yA (by tauto)) n.symm (by tauto)
      · have e : c y = c x + 1 := by rw [yj]; simp [j, wx]
        rw [pair_comm]
        exact ov_tr_cross hT (by tauto) (ov_in hT hw xA wx) n (by tauto)
    have a1 := (card_le_card s).trans (card_union_le _ _)
    have a2 := card_union_le S ({u ∈ A | u ≠ x ∧ U x u} ∪
        {u ∈ A | (c x = c u + 1 ∧ adj x u) ∨ (c u = c x + 1 ∧ adj u x)})
    have a3 := card_union_le {u ∈ A | u ≠ x ∧ U x u}
        {u ∈ A | (c x = c u + 1 ∧ adj x u) ∨ (c u = c x + 1 ∧ adj u x)}
    have a4 := hd x xA
    have a5 := h.loc x xA
    have a6 := (abs_le.1 (h.size j)).1
    have t1 := h.t1
    have t2 := h.t2
    have t3 := h.t3
    unfold degIn at a4
    unfold defAt at a5
    have a7 : #{v ∈ A | c v = j} ≤ #(C x) + (4 * (k + 1) + (k +
      #{u ∈ A | (c x = c u + 1 ∧ adj x u) ∨ (c u = c x + 1 ∧ adj u x)})) := by omega
    have a8 : (#{v ∈ A | c v = j} : ℝ) ≤ #(C x) + (4 * (k + 1) + (k +
      #{u ∈ A | (c x = c u + 1 ∧ adj x u) ∨ (c u = c x + 1 ∧ adj u x)})) := by exact_mod_cast a7
    have : ((4 * (k + 1) : ℕ) : ℝ) ≤ #(C x) := by push_cast; linarith
    exact hS.le.trans (by exact_mod_cast this)
  obtain ⟨g, gi, gm⟩ := (all_card_le_biUnion_card_iff_exists_injective
    (fun x : S => C x)).1 (fun T => by
      rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · calc #T ≤ Fintype.card S := card_le_univ T
          _ = #S := Fintype.card_coe S
          _ ≤ #(C x) := hC x x.2
          _ ≤ _ := card_le_card (subset_biUnion_of_mem (fun x : S => C x) hx))
  have gm' : ∀ x, g x ∈ A ∧ g x ∉ S ∧ ¬ U x (g x) ∧ Tr adj {w, ↑x, g x} := fun x =>
    mem_filter.1 (gm x)
  refine ⟨univ.image fun x : S => ((x : V), g x), ⟨⟨fun p hp => ?_, fun p hp q hq n => ?_⟩,
    fun p hp => ?_⟩, fun x hx => ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    exact fun e => (gm' x).2.1 (by simp only at e; rw [← e]; exact x.2)
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    obtain ⟨y, -, rfl⟩ := mem_image.1 hq
    have nx : x ≠ y := fun e => n (by rw [e])
    exact ⟨fun e => nx (Subtype.ext e),
      fun e => (gm' y).2.1 (by simp only at e; rw [← e]; exact x.2), fun e => nx (gi e)⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    exact ⟨(mem_ovS.1 x.2).1, (gm' x).1, (gm' x).2.2⟩
  · exact mem_ovs.2 ⟨_, mem_image_of_mem _ (mem_univ ⟨x, hx⟩), Or.inl rfl⟩
  · refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_coe]; exact hS.le

/-- The matching before the last step. -/
lemma ov_before (hC : CellsStmt) (hT : IsTour adj) (hw : w ∉ A) {k : ℕ} {t : ℝ}
    (h : OVNum adj A c w k t) (hd : ∀ v ∈ A, degIn A U v ≤ k) :
    ∃ M Mc, Mc ⊆ M ∧ OVG adj A U w M ∧ #Mc = ⌈(#A : ℝ) / 3⌉₊ + 100 * (k + 1) ∧
      (∀ p ∈ Mc, c p.1 ≠ c p.2) ∧
      ∀ b, ovY adj A w M b = ∅ ∨ 2 * k + 1 ≤ #(ovY adj A w M b) := by
  by_cases hb : ∃ b, #(ovS adj A w b) < 4 * (k + 1)
  · obtain ⟨b, hb⟩ := hb
    obtain ⟨M1, g1, s1, c1⟩ := ov_prep hT hw h hd b hb
    obtain ⟨Mc, g, cM, d, x⟩ := ov_cross hC hT hw h hd (ovs M1) (by rw [g1.1.card_ovs]; omega)
    refine ⟨M1 ∪ Mc, Mc, subset_union_right, g1.union g d, cM, x, fun b' => ?_⟩
    by_cases e : b' ↔ b
    · left
      refine eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨a1, a2, a3⟩ := mem_ovY.1 hv
      rw [ovs_union] at a2
      exact a2 (mem_union_left _ (s1 (mem_ovS.2 ⟨a1, a3.trans e⟩)))
    · right
      have s : A ⊆ ovY adj A w (M1 ∪ Mc) b' ∪ ovs (M1 ∪ Mc) := by
        intro v hv
        by_cases a : v ∈ ovs (M1 ∪ Mc)
        · exact mem_union_right _ a
        · refine mem_union_left _ (mem_ovY.2 ⟨hv, a, ?_⟩)
          have : ¬ (adj w v ↔ b) := fun e => a (by
            rw [ovs_union]; exact mem_union_left _ (s1 (mem_ovS.2 ⟨hv, e⟩)))
          tauto
      have a1 := (card_le_card s).trans (card_union_le _ _)
      rw [(g1.union g d).1.card_ovs] at a1
      have a2 := card_union_le M1 Mc
      have a3 : #A ≤ #(ovY adj A w (M1 ∪ Mc) b') +
        2 * (4 * (k + 1) + (⌈(#A : ℝ) / 3⌉₊ + 100 * (k + 1))) := by omega
      have a4 : (#A : ℝ) ≤ #(ovY adj A w (M1 ∪ Mc) b') +
        2 * (4 * (k + 1) + (⌈(#A : ℝ) / 3⌉₊ + 100 * (k + 1))) := by exact_mod_cast a3
      have a5 := Nat.ceil_lt_add_one (show 0 ≤ (#A : ℝ) / 3 by positivity)
      have t1 := h.t1
      have t2 := h.t2
      have t3 := h.t3
      have : ((2 * k + 1 : ℕ) : ℝ) ≤ #(ovY adj A w (M1 ∪ Mc) b') := by push_cast; linarith
      exact_mod_cast this
  · push Not at hb
    obtain ⟨Z1, z1, c1⟩ := exists_subset_card_eq (hb True)
    obtain ⟨Z2, z2, c2⟩ := exists_subset_card_eq (hb False)
    obtain ⟨Mc, g, cM, d, x⟩ := ov_cross hC hT hw h hd (Z1 ∪ Z2)
      ((card_union_le _ _).trans (by omega))
    refine ⟨Mc, Mc, Subset.rfl, g, cM, x, fun b => Or.inr ?_⟩
    by_cases e : b
    · refine le_trans (by omega) (card_le_card (s := Z1) fun v hv => ?_)
      obtain ⟨a1, a2⟩ := mem_ovS.1 (z1 hv)
      exact mem_ovY.2 ⟨a1, disjoint_left.1 d (mem_union_left _ hv), by tauto⟩
    · refine le_trans (by omega) (card_le_card (s := Z2) fun v hv => ?_)
      obtain ⟨a1, a2⟩ := mem_ovS.1 (z2 hv)
      exact mem_ovY.2 ⟨a1, disjoint_left.1 d (mem_union_right _ hv), by tauto⟩

end Main

/-- 7.2 for one vertex. -/
theorem oneVertex {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10 ^ 9) (hC : CellsStmt) :
    OneVertexStmt η := by
  refine ⟨⌈10 ^ 6 / η⌉₊, fun V adj A c U w k hT hU hn hw hk hA hd he => ?_⟩
  have h := ovNum h0 h1 (Nat.ceil_le.1 hn) hk hA he
  obtain ⟨M, Mc, s, g, cM, x, hY⟩ := ov_before hC hT hw h hd
  obtain ⟨M', s', g', e⟩ := ov_complete hT hU hw hd g hY
  obtain ⟨D, d1, d2, d3, d4, d5, d6⟩ := ov_finish hU hw g' (s.trans s') x e
  refine ⟨D, d1, d2, d3, d4, d5, ?_⟩
  have a := Nat.le_ceil ((#A : ℝ) / 3)
  have b : (2 * #Mc : ℝ) ≤ #{p ∈ A ×ˢ A | Cov D p.1 p.2 ∧ c p.1 ≠ c p.2} := by exact_mod_cast d6
  rw [cM] at b
  push_cast at b
  linarith

end LargeN
