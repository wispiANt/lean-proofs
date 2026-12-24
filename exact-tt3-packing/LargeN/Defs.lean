module

public import Mathlib

@[expose] public section

/-!
# Shared definitions

Triples are 3-element vertex sets. `n` is the number of vertices. All decidability is classical.
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-- `adj` is a tournament. -/
def IsTour (adj : V → V → Prop) : Prop :=
  (∀ u, ¬ adj u u) ∧ ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)

/-- The set `T` spans a transitive triple. -/
def Tr (adj : V → V → Prop) (T : Finset V) : Prop :=
  ∃ x y z, adj x y ∧ adj y z ∧ adj x z ∧ T = {x, y, z}

/-- The pair `x, y` is covered by a member of `D`. -/
def Cov (D : Finset (Finset V)) (x y : V) : Prop := x ≠ y ∧ ∃ T ∈ D, x ∈ T ∧ y ∈ T

/-- Arc-disjoint transitive triples inside `S`. -/
def IsPack (adj : V → V → Prop) (S : Finset V) (D : Finset (Finset V)) : Prop :=
  (∀ T ∈ D, T ⊆ S ∧ Tr adj T) ∧ ∀ T ∈ D, ∀ T' ∈ D, T ≠ T' → #(T ∩ T') ≤ 1

/-- `un(T[S]) ≤ m`: some packing inside `S` leaves at most `m` arcs of `S` uncovered. -/
def Unc (adj : V → V → Prop) (S : Finset V) (m : ℕ) : Prop :=
  ∃ D, IsPack adj S D ∧ (#S).choose 2 ≤ 3 * #D + m

/-- The class sizes of `c` on `S` differ by at most one. -/
def Balanced (S : Finset V) (c : V → Fin 3) : Prop :=
  ∀ i j, #{v ∈ S | c v = i} ≤ #{v ∈ S | c v = j} + 1

/-- Arcs inside `S` from class `i + 1` to class `i`. -/
def defects (adj : V → V → Prop) (S : Finset V) (c : V → Fin 3) : Finset (V × V) :=
  {p ∈ S ×ˢ S | c p.1 = c p.2 + 1 ∧ adj p.1 p.2}

/-- `dist(T[S]) < d`. -/
def DistLT (adj : V → V → Prop) (S : Finset V) (d : ℝ) : Prop :=
  ∃ c : V → Fin 3, Balanced S c ∧ (#(defects adj S c) : ℝ) < d

/-- `⌈n(n-3)/6⌉` for `n ≥ 3`. -/
def yus (n : ℕ) : ℕ := (n * (n - 3) + 5) / 6

variable {adj : V → V → Prop}

namespace IsTour

variable (h : IsTour adj)
include h

lemma ne {u v : V} (e : adj u v) : u ≠ v := fun x => h.1 v (x ▸ e)
lemma asymm {u v : V} (e : adj u v) : ¬ adj v u := (h.2 u v (h.ne e)).1 e
lemma of_not {u v : V} (n : u ≠ v) (e : ¬ adj u v) : adj v u := by
  by_contra e'; exact e ((h.2 u v n).2 e')
lemma total {u v : V} (n : u ≠ v) : adj u v ∨ adj v u := by
  by_cases e : adj u v
  · exact Or.inl e
  · exact Or.inr (h.of_not n e)

/-- Restriction to a subtype. -/
lemma sub (p : V → Prop) : IsTour (fun x y : Subtype p => adj x y) :=
  ⟨fun u => h.1 u, fun u v n => h.2 u v fun e => n (Subtype.ext e)⟩

/-- (1.1), out-neighbours. -/
lemma tr_out {v x y : V} (hx : adj v x) (hy : adj v y) (n : x ≠ y) : Tr adj {v, x, y} := by
  rcases h.total n with e | e
  · exact ⟨v, x, y, hx, e, hy, rfl⟩
  · exact ⟨v, y, x, hy, e, hx, by rw [pair_comm]⟩

/-- (1.1), in-neighbours. -/
lemma tr_in {v x y : V} (hx : adj x v) (hy : adj y v) (n : x ≠ y) : Tr adj {v, x, y} := by
  rcases h.total n with e | e
  · exact ⟨x, y, v, e, hy, hx, by ext; simp; tauto⟩
  · exact ⟨y, x, v, e, hx, hy, by ext; simp; tauto⟩

lemma card_tr {T : Finset V} (hT : Tr adj T) : #T = 3 := by
  obtain ⟨x, y, z, a, b, c, rfl⟩ := hT
  exact card_eq_three.2 ⟨x, y, z, h.ne a, h.ne c, h.ne b, rfl⟩

lemma out_add_in {A : Finset V} {v : V} (hv : v ∈ A) :
    #{u ∈ A | adj v u} + #{u ∈ A | adj u v} = #A - 1 := by
  rw [← card_erase_of_mem hv, ← card_union_of_disjoint]
  · congr 1; ext u
    simp only [mem_union, mem_filter, mem_erase]
    by_cases huv : u = v
    · subst huv; simp [h.1 u]
    · have := h.2 u v huv; tauto
  · rw [disjoint_left]; intro u hu hu'
    exact h.asymm (mem_filter.1 hu).2 (mem_filter.1 hu').2

/-- Arcs inside `A`, counted by tails. -/
lemma two_mul_sum_out (A : Finset V) :
    2 * ∑ v ∈ A, #{u ∈ A | adj v u} = #A * (#A - 1) := by
  have e : ∑ v ∈ A, #{u ∈ A | adj v u} = ∑ v ∈ A, #{u ∈ A | adj u v} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow adj
  calc 2 * ∑ v ∈ A, #{u ∈ A | adj v u}
      = ∑ v ∈ A, (#{u ∈ A | adj v u} + #{u ∈ A | adj u v}) := by
        rw [sum_add_distrib, ← e, two_mul]
    _ = ∑ _v ∈ A, (#A - 1) := sum_congr rfl fun v hv => h.out_add_in hv
    _ = _ := by rw [sum_const, smul_eq_mul]

end IsTour

lemma Cov.symm {D : Finset (Finset V)} {x y : V} (h : Cov D x y) : Cov D y x :=
  ⟨h.1.symm, let ⟨T, hT, a, b⟩ := h.2; ⟨T, hT, b, a⟩⟩

lemma cov_union {D D' : Finset (Finset V)} {x y : V} :
    Cov (D ∪ D') x y ↔ Cov D x y ∨ Cov D' x y := by
  simp only [Cov, mem_union]
  constructor
  · rintro ⟨n, T, h | h, a, b⟩
    · exact Or.inl ⟨n, T, h, a, b⟩
    · exact Or.inr ⟨n, T, h, a, b⟩
  · rintro (⟨n, T, h, a, b⟩ | ⟨n, T, h, a, b⟩)
    · exact ⟨n, T, Or.inl h, a, b⟩
    · exact ⟨n, T, Or.inr h, a, b⟩

lemma IsPack.mono {S S' : Finset V} {D : Finset (Finset V)} (hD : IsPack adj S D) (h : S ⊆ S') :
    IsPack adj S' D := ⟨fun T hT => ⟨(hD.1 T hT).1.trans h, (hD.1 T hT).2⟩, hD.2⟩

lemma IsPack.subset {S : Finset V} {D D' : Finset (Finset V)} (hD : IsPack adj S D) (h : D' ⊆ D) :
    IsPack adj S D' := ⟨fun T hT => hD.1 T (h hT), fun T hT T' hT' => hD.2 T (h hT) T' (h hT')⟩

/-- Two packings without a common covered pair can be joined. -/
lemma IsPack.union (h : IsTour adj) {S : Finset V} {D D' : Finset (Finset V)}
    (hD : IsPack adj S D) (hD' : IsPack adj S D') (hd : ∀ x y, Cov D x y → ¬ Cov D' x y) :
    IsPack adj S (D ∪ D') ∧ #(D ∪ D') = #D + #D' := by
  have key : ∀ T ∈ D, ∀ T' ∈ D', #(T ∩ T') ≤ 1 := by
    intro T hT T' hT'
    by_contra hc
    obtain ⟨x, hx, y, hy, n⟩ := one_lt_card.1 (not_le.1 hc)
    rw [mem_inter] at hx hy
    exact hd x y ⟨n, T, hT, hx.1, hy.1⟩ ⟨n, T', hT', hx.2, hy.2⟩
  refine ⟨⟨fun T hT => ?_, fun T hT T' hT' n => ?_⟩, card_union_of_disjoint ?_⟩
  · rcases mem_union.1 hT with a | a
    · exact hD.1 T a
    · exact hD'.1 T a
  · rcases mem_union.1 hT with a | a <;> rcases mem_union.1 hT' with b | b
    · exact hD.2 T a T' b n
    · exact key T a T' b
    · rw [inter_comm]; exact key T' b T a
    · exact hD'.2 T a T' b n
  · rw [disjoint_left]; intro T a b
    have := key T a T b
    rw [inter_self, h.card_tr (hD.1 T a).2] at this
    omega

/-- A packing covers `6 |D|` ordered pairs. -/
lemma IsPack.card_cov (h : IsTour adj) {S : Finset V} {D : Finset (Finset V)}
    (hD : IsPack adj S D) : #{p ∈ S ×ˢ S | Cov D p.1 p.2} = 6 * #D := by
  have e : {p ∈ S ×ˢ S | Cov D p.1 p.2} = D.biUnion fun T => T.offDiag := by
    ext ⟨x, y⟩
    rw [mem_filter, mem_product, mem_biUnion]
    constructor
    · rintro ⟨-, n, T, hT, a, b⟩; exact ⟨T, hT, mem_offDiag.2 ⟨a, b, n⟩⟩
    · rintro ⟨T, hT, hp⟩
      obtain ⟨a, b, n⟩ := mem_offDiag.1 hp
      exact ⟨⟨(hD.1 T hT).1 a, (hD.1 T hT).1 b⟩, n, T, hT, a, b⟩
  rw [e, card_biUnion, sum_congr rfl (g := fun _ => 6), sum_const, smul_eq_mul, mul_comm]
  · intro T hT; rw [offDiag_card, h.card_tr (hD.1 T hT).2]
  · intro T hT T' hT' n
    refine disjoint_left.2 ?_; rintro ⟨x, y⟩ a b
    rw [mem_offDiag] at a b
    exact absurd (hD.2 T hT T' hT' n)
      (not_le.2 (one_lt_card.2 ⟨x, mem_inter.2 ⟨a.1, b.1⟩, y, mem_inter.2 ⟨a.2.1, b.2.1⟩, a.2.2⟩))

/-- Bound `un` by counting uncovered ordered pairs. -/
lemma unc_of_uncovered (h : IsTour adj) {S : Finset V} {D : Finset (Finset V)}
    (hD : IsPack adj S D) {m : ℕ}
    (hm : #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ ¬ Cov D p.1 p.2} ≤ 2 * m) : Unc adj S m := by
  refine ⟨D, hD, ?_⟩
  have h1 := hD.card_cov h
  have h2 : #S.offDiag = #{p ∈ S ×ˢ S | Cov D p.1 p.2} +
      #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ ¬ Cov D p.1 p.2} := by
    rw [← card_union_of_disjoint]
    · congr 1; ext ⟨x, y⟩
      simp only [mem_offDiag, mem_union, mem_filter, mem_product]
      constructor
      · rintro ⟨a, b, n⟩
        by_cases c : Cov D x y
        · exact Or.inl ⟨⟨a, b⟩, c⟩
        · exact Or.inr ⟨⟨a, b⟩, n, c⟩
      · rintro (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, n, -⟩)
        · exact ⟨a, b, c.1⟩
        · exact ⟨a, b, n⟩
    · rw [disjoint_left]; intro p a b
      exact (mem_filter.1 b).2.2 (mem_filter.1 a).2
  have h3 : 2 * (#S).choose 2 = #S.offDiag := by
    rw [offDiag_card, Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
      Nat.mul_sub_one]
  omega

/-- Lemma 4.1. -/
theorem small_out (h : IsTour adj) (S : Finset V) (t : ℕ) :
    #{v ∈ S | #{u ∈ S | adj v u} ≤ t} ≤ 2 * t + 1 := by
  set A := {v ∈ S | #{u ∈ S | adj v u} ≤ t} with hA
  by_contra hc
  have h1 := h.two_mul_sum_out A
  have h2 : ∑ v ∈ A, #{u ∈ A | adj v u} ≤ #A * t := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun v hv => ?_
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (mem_filter.1 hv).2
  have h3 : #A * (2 * t) < #A * (#A - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  nlinarith

lemma IsTour.flip (h : IsTour adj) : IsTour (fun x y => adj y x) :=
  ⟨h.1, fun u v n => h.2 v u n.symm⟩

/-- Lemma 4.1 for in-degrees. -/
theorem small_in (h : IsTour adj) (S : Finset V) (t : ℕ) :
    #{v ∈ S | #{u ∈ S | adj u v} ≤ t} ≤ 2 * t + 1 := small_out h.flip S t

/-- `L₀(n) ∈ {n - 1, n}`. -/
lemma L0_bounds {n : ℕ} (hn : 3 ≤ n) :
    n - 1 + 3 * yus n ≤ n.choose 2 ∧ n.choose 2 ≤ 3 * yus n + n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h2 : 2 * (3 + k).choose 2 = (3 + k) * (2 + k) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    congr 1; omega
  have hy : yus (3 + k) = ((3 + k) * k + 5) / 6 := by simp [yus]
  have hmod : ((3 + k) * k) % 6 = 0 ∨ ((3 + k) * k) % 6 = 4 := by
    have : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
    rw [Nat.mul_mod, Nat.add_mod]
    interval_cases k % 6 <;> simp
  have h3 : (3 + k) * (2 + k) = (3 + k) * k + 2 * (3 + k) := by ring
  omega

end LargeN
