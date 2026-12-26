module

public import MCycles.Sums

@[expose] public section

/-!
# Products of signs over the edges of a graph

A graph on the index set `ι` is an oriented edge set `H` (at most one of `(i, j)`, `(j, i)`).
`aH H A y` is the product of `A (y i) (y j)` over `H`, and `dg H v` the degree of `v`.
-/

namespace SavchenkoEight
open Finset Matrix

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [Fintype V] [DecidableEq V]

/-- `H` is an oriented graph with all edges inside `S`. -/
def Ori (S : Finset ι) (H : Finset (ι × ι)) : Prop :=
  ∀ p ∈ H, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ (p.2, p.1) ∉ H

/-- Neighbours of `v`. -/
def nb (H : Finset (ι × ι)) (v : ι) : Finset ι := univ.filter fun z => (v, z) ∈ H ∨ (z, v) ∈ H
def dg (H : Finset (ι × ι)) (v : ι) : ℕ := (nb H v).card

def aH (H : Finset (ι × ι)) (A : Matrix V V ℝ) (y : ι → V) : ℝ := ∏ p ∈ H, A (y p.1) (y p.2)

/-- A sign. -/
def Sg (ε : ℝ) : Prop := ε = 1 ∨ ε = -1

theorem Sg.mul {a b : ℝ} (ha : Sg a) (hb : Sg b) : Sg (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [Sg]
theorem Sg.abs {a : ℝ} (ha : Sg a) : |a| = 1 := by rcases ha with rfl | rfl <;> simp

theorem mem_nb {H : Finset (ι × ι)} {v z : ι} : z ∈ nb H v ↔ (v, z) ∈ H ∨ (z, v) ∈ H := by
  simp [nb]
theorem nb_comm {H : Finset (ι × ι)} {v z : ι} : z ∈ nb H v ↔ v ∈ nb H z := by
  rw [mem_nb, mem_nb, or_comm]
theorem Ori.nb_sub {S : Finset ι} {H : Finset (ι × ι)} (h : Ori S H) (v : ι) :
    nb H v ⊆ S.erase v := by
  intro z hz
  rw [mem_nb] at hz
  rw [mem_erase]
  rcases hz with g | g
  · exact ⟨(h _ g).2.2.1.symm, (h _ g).2.1⟩
  · exact ⟨(h _ g).2.2.1, (h _ g).1⟩
theorem Ori.mem_of_nb {S : Finset ι} {H : Finset (ι × ι)} (h : Ori S H) {v z : ι}
    (hz : z ∈ nb H v) : v ∈ S := by
  have := h.nb_sub z (nb_comm.mp hz); exact mem_of_mem_erase this
theorem Ori.dg_zero {S : Finset ι} {H : Finset (ι × ι)} (h : Ori S H) {v : ι} (hv : v ∉ S) :
    dg H v = 0 := by
  rw [dg, card_eq_zero, eq_empty_iff_forall_notMem]
  exact fun z hz => hv (h.mem_of_nb hz)

theorem aH_abs {S : Finset ι} {H : Finset (ι × ι)} (A : Matrix V V ℝ) (hA : IsSgn A)
    (y : ι → V) : |aH H A y| ≤ 1 := by
  rw [aH, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => hA.abs_le1 _ _

/-- Remove the edge between `w` and `x`. -/
theorem pull {S : Finset ι} {H : Finset (ι × ι)} (h : Ori S H) {w x : ι} (hx : x ∈ nb H w) :
    ∃ ε H', Sg ε ∧ Ori S H' ∧ (∀ v, nb H' v = if v = w then (nb H w).erase x else
      if v = x then (nb H x).erase w else nb H v) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (y : ι → V), IsSgn A →
        aH H A y = ε * (A (y x) (y w) * aH H' A y) := by
  have xw : x ≠ w := ne_of_mem_erase (h.nb_sub w hx)
  have main : ∀ p ∈ H, p = (x, w) ∨ p = (w, x) → Ori S (H.erase p) ∧
      (∀ v, nb (H.erase p) v = if v = w then (nb H w).erase x else
      if v = x then (nb H x).erase w else nb H v) := by
    intro p hp e
    refine ⟨fun q hq => ?_, fun v => ?_⟩
    · obtain ⟨a, b, c, d⟩ := h q (mem_of_mem_erase hq)
      exact ⟨a, b, c, fun g => d (mem_of_mem_erase g)⟩
    · have o := (h p hp).2.2.2
      ext z
      rcases e with rfl | rfl <;> by_cases vw : v = w <;> by_cases vx : v = x <;>
        by_cases zw : z = w <;> by_cases zx : z = x <;>
        simp_all [mem_nb, xw.symm]
  rcases mem_nb.mp hx with g | g
  · obtain ⟨m1, m2⟩ := main _ g (Or.inr rfl)
    refine ⟨-1, H.erase (w, x), Or.inr rfl, m1, m2, fun V _ _ A y hA => ?_⟩
    rw [aH, ← mul_prod_erase H _ g]
    simp only [aH]
    rw [hA.skew (y x) (y w)]; ring
  · obtain ⟨m1, m2⟩ := main _ g (Or.inl rfl)
    refine ⟨1, H.erase (x, w), Or.inl rfl, m1, m2, fun V _ _ A y hA => ?_⟩
    rw [aH, ← mul_prod_erase H _ g]
    simp only [aH]; ring

/-- Multiplication by one more sign. -/
theorem push {S : Finset ι} {H : Finset (ι × ι)} (h : Ori S H) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (ij : i ≠ j) : ∃ ε H', Sg ε ∧ Ori S H' ∧
      (∀ v, dg H' v ≤ dg H v + if v = i ∨ v = j then 1 else 0) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (y : ι → V), IsSgn A →
        Set.InjOn y S → A (y i) (y j) * aH H A y = ε * aH H' A y := by
  by_cases g : j ∈ nb H i
  · obtain ⟨ε, H', e1, o, n, a⟩ := pull h g
    refine ⟨-ε, H', ?_, o, fun v => ?_, fun V _ _ A y hA inj => ?_⟩
    · rcases e1 with rfl | rfl <;> simp [Sg]
    · refine le_trans (card_le_card ?_) (Nat.le_add_right _ _)
      rw [n v]
      split_ifs with a b
      · subst a; exact erase_subset _ _
      · subst b; exact erase_subset _ _
      · exact Subset.refl _
    · have ne : y i ≠ y j := fun e => ij (inj hi hj e)
      rw [a V A y hA, hA.skew (y i) (y j)]
      linear_combination -ε * aH H' A y * hA.sq _ _ ne
  · rw [mem_nb, not_or] at g
    refine ⟨1, insert (i, j) H, Or.inl rfl, ?_, fun v => ?_, fun V _ _ A y hA inj => ?_⟩
    · intro p hp
      rw [mem_insert] at hp
      rcases hp with rfl | hp
      · refine ⟨hi, hj, ij, ?_⟩
        rw [mem_insert, not_or]
        exact ⟨fun e => ij (Prod.mk.inj e).2, g.2⟩
      · obtain ⟨a, b, c, d⟩ := h p hp
        refine ⟨a, b, c, ?_⟩
        rw [mem_insert, not_or]
        refine ⟨fun e => g.2 ?_, d⟩
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [← e1, ← e2]; exact hp
    · by_cases vi : v = i
      · subst vi
        have : nb (insert (v, j) H) v ⊆ insert j (nb H v) := by
          intro z; simp only [mem_nb, mem_insert, Prod.mk.injEq]; tauto
        simpa [dg] using (card_le_card this).trans (card_insert_le _ _)
      · by_cases vj : v = j
        · subst vj
          have : nb (insert (i, v) H) v ⊆ insert i (nb H v) := by
            intro z; simp only [mem_nb, mem_insert, Prod.mk.injEq]; tauto
          simpa [dg] using (card_le_card this).trans (card_insert_le _ _)
        · have : nb (insert (i, j) H) v ⊆ nb H v := by
            intro z; simp only [mem_nb, mem_insert, Prod.mk.injEq]; tauto
          simpa [vi, vj, dg] using card_le_card this
    · rw [one_mul]; unfold aH; rw [prod_insert g.1]

/-- A product does not depend on the value at an isolated vertex. -/
theorem aH_update {H : Finset (ι × ι)} {w : ι} (hw : nb H w = ∅) (A : Matrix V V ℝ) (y : ι → V)
    (v : V) : aH H A (Function.update y w v) = aH H A y := by
  refine prod_congr rfl fun p hp => ?_
  have h1 : p.1 ≠ w := by
    rintro rfl
    have : p.2 ∈ nb H p.1 := mem_nb.mpr (Or.inl hp)
    rw [hw] at this; simp at this
  have h2 : p.2 ≠ w := by
    rintro rfl
    have : p.1 ∈ nb H p.2 := mem_nb.mpr (Or.inr hp)
    rw [hw] at this; simp at this
  rw [Function.update_of_ne h1, Function.update_of_ne h2]

theorem Ori.erase {S : Finset ι} {H : Finset (ι × ι)} (h : Ori S H) {w : ι} (hw : nb H w = ∅) :
    Ori (S.erase w) H := by
  intro p hp
  obtain ⟨a, b, c, d⟩ := h p hp
  refine ⟨mem_erase.mpr ⟨?_, a⟩, mem_erase.mpr ⟨?_, b⟩, c, d⟩
  · rintro rfl
    have : p.2 ∈ nb H p.1 := mem_nb.mpr (Or.inl hp)
    rw [hw] at this; simp at this
  · rintro rfl
    have : p.1 ∈ nb H p.2 := mem_nb.mpr (Or.inr hp)
    rw [hw] at this; simp at this

/-! ### The potential -/

/-- The number of forced losses of a degree function. -/
def Lf (S : Finset ι) (d : ι → ℕ) : ℕ := ∑ v ∈ S, (d v - 1) / 2

theorem Lf_step {S : Finset ι} {w z : ι} (hw : w ∈ S) {d d' : ι → ℕ}
    (h : ∀ v ∈ S.erase w, d' v ≤ d v + if v = z then 2 else 0) :
    Lf (S.erase w) d' ≤ Lf S d + 1 := by
  have a : Lf (S.erase w) d' ≤ ∑ v ∈ S.erase w, ((d v - 1) / 2 + if v = z then 1 else 0) := by
    refine sum_le_sum fun v hv => ?_
    have := h v hv
    split_ifs at this ⊢ <;> omega
  have b : ∑ v ∈ S.erase w, (if v = z then 1 else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> simp
  have c : ∑ v ∈ S.erase w, (d v - 1) / 2 ≤ Lf S d :=
    sum_le_sum_of_subset (erase_subset _ _)
  rw [sum_add_distrib] at a
  omega

theorem Lf_mono {S S' : Finset ι} (hS : S' ⊆ S) {d d' : ι → ℕ} (h : ∀ v ∈ S', d' v ≤ d v) :
    Lf S' d' ≤ Lf S d := by
  refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset hS)
  have := h v hv
  omega

/-- A vertex of degree one. -/
theorem pull_one {S : Finset ι} {H : Finset (ι × ι)} (h : Ori S H) {w : ι} (hw : dg H w = 1) :
    ∃ x ε H', x ∈ nb H w ∧ Sg ε ∧ Ori (S.erase w) H' ∧ nb H' w = ∅ ∧
      (∀ v ∈ S.erase w, dg H v = dg H' v + if v = x then 1 else 0) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (y : ι → V), IsSgn A →
        aH H A y = ε * (A (y x) (y w) * aH H' A y) := by
  obtain ⟨x, hx⟩ := card_eq_one.mp hw
  have hx' : x ∈ nb H w := by rw [hx]; simp
  obtain ⟨ε, H', e, o, n, a⟩ := pull h hx'
  have n0 : nb H' w = ∅ := by rw [n w, ite_eq_left rfl, hx]; simp
  refine ⟨x, ε, H', hx', e, o.erase n0, n0, fun v hv => ?_, a⟩
  have vw := ne_of_mem_erase hv
  simp only [dg, n v, ite_eq_right vw]
  split_ifs with g
  · subst g
    rw [card_erase_of_mem (nb_comm.mp hx')]
    have : 0 < (nb H v).card := card_pos.mpr ⟨w, nb_comm.mp hx'⟩
    omega
  · rfl

/-- A vertex of degree two. -/
theorem pull_two {S : Finset ι} {H : Finset (ι × ι)} (h : Ori S H) {w : ι} (hw : dg H w = 2) :
    ∃ x u ε H', x ∈ nb H w ∧ u ∈ nb H w ∧ x ≠ u ∧ Sg ε ∧ Ori (S.erase w) H' ∧
      nb H' w = ∅ ∧
      (∀ v ∈ S.erase w, dg H v = dg H' v + if v = x ∨ v = u then 1 else 0) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (y : ι → V), IsSgn A →
        aH H A y = ε * (A (y x) (y w) * A (y u) (y w) * aH H' A y) := by
  obtain ⟨x, hx'⟩ := card_pos.mp (show 0 < (nb H w).card by rw [dg] at hw; omega)
  obtain ⟨ε, H', e, o, n, a⟩ := pull h hx'
  have n1 : dg H' w = 1 := by
    rw [dg, n w, ite_eq_left rfl, card_erase_of_mem hx']; show dg H w - 1 = 1; omega
  obtain ⟨u, ε', H'', hu, e', o', n0, d, a'⟩ := pull_one o n1
  rw [n w, ite_eq_left rfl, mem_erase] at hu
  refine ⟨x, u, ε * ε', H'', hx', hu.2, hu.1.symm, e.mul e', o', n0, fun v hv => ?_,
    fun V _ _ A y hA => ?_⟩
  · have vw := ne_of_mem_erase hv
    have q := d v hv
    simp only [dg, n v, ite_eq_right vw] at q ⊢
    by_cases g : v = x
    · subst g
      rw [ite_eq_left rfl, card_erase_of_mem (nb_comm.mp hx'), ite_eq_right hu.1.symm] at q
      have : 0 < (nb H v).card := card_pos.mpr ⟨w, nb_comm.mp hx'⟩
      simp only [true_or, ite_true]; omega
    · rw [ite_eq_right g] at q
      simp only [g, false_or]; exact q
  · rw [a V A y hA, a' V A y hA]; ring

end SavchenkoEight
