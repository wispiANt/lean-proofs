module

public import Mathlib
public import OddReg.Projection

@[expose] public section

/-!
# Orient an even loopless edge set and split it

Every vertex `x` of degree `D x = #{e ∈ E | x ∈ e}` (even, `≤ 2k`) gets `D x / 2` slots
`(x, j)`, `j < D x / 2`. Hall's theorem matches every edge injectively to a slot at one of its
endpoints: for a set `B` of edges, its endpoints carry at least `2|B|` incidences, and evenness
turns full degrees into exactly twice the slots. Globally both counts equal `|E|`, so the
matching is onto. Each edge is directed out of its matched endpoint (its *tail*): outdegree is
the slot fiber `D x / 2`, indegree the remaining `D x - D x / 2 = D x / 2`.
`parts_of_arcs` then splits `E` into `k` parts, every vertex meeting `0` or `2` edges of each.
No connectivity and no cycle library are used.
-/

namespace OddReg

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Handshake for a loopless edge set: incidences are twice the edges. -/
theorem sum_inc_card (B : Finset (Sym2 V)) (hB : ∀ x, s(x, x) ∉ B) :
    ∑ x, (B.filter fun e => x ∈ e).card = 2 * B.card := by
  simp only [card_filter]
  rw [sum_comm, card_eq_sum_ones, mul_sum, mul_one]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by
      rintro rfl
      exact hB a he
    rw [← card_filter]
    have : (univ.filter fun x => x ∈ s(a, b)) = {a, b} := by
      ext x
      simp [Sym2.mem_iff]
    rw [this, card_pair hab]

/-- Half the degrees sum to `|E|` when every degree is even. -/
theorem sum_half (E : Finset (Sym2 V)) (hloop : ∀ x, s(x, x) ∉ E)
    (hev : ∀ x, Even (E.filter fun e => x ∈ e).card) :
    ∑ x, (E.filter fun e => x ∈ e).card / 2 = E.card := by
  have h := sum_inc_card E hloop
  have h2 : ∑ x, (E.filter fun e => x ∈ e).card =
      2 * ∑ x, (E.filter fun e => x ∈ e).card / 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => (Nat.two_mul_div_two_of_even (hev x)).symm
  omega

/-- The slots: `(x, j)` with `j < D x / 2` (all below `k` when `D x ≤ 2k`). -/
def slots (E : Finset (Sym2 V)) (k : ℕ) : Finset (V × ℕ) :=
  (univ ×ˢ range k).filter fun p => p.2 < (E.filter fun e => p.1 ∈ e).card / 2

theorem slots_fiber (E : Finset (Sym2 V)) (k : ℕ) (x : V)
    (hx : (E.filter fun e => x ∈ e).card / 2 ≤ k) :
    ((slots E k).filter fun p => p.1 = x).card = (E.filter fun e => x ∈ e).card / 2 := by
  have : ((slots E k).filter fun p => p.1 = x) =
      (range ((E.filter fun e => x ∈ e).card / 2)).image fun j => (x, j) := by
    ext ⟨a, j⟩
    simp only [slots, mem_filter, mem_product, mem_univ, mem_range, true_and, mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hj'⟩, rfl⟩
      exact ⟨j, hj', rfl, rfl⟩
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨⟨by omega, hi⟩, rfl⟩
  rw [this, card_image_of_injective _ (fun i j h => by simpa using h), card_range]

/-- Count 2 (global): there are exactly `|E|` slots. -/
theorem card_slots (E : Finset (Sym2 V)) (k : ℕ) (hloop : ∀ x, s(x, x) ∉ E)
    (hdeg : ∀ x, Even (E.filter fun e => x ∈ e).card ∧ (E.filter fun e => x ∈ e).card ≤ 2 * k) :
    (slots E k).card = E.card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun p _ => mem_univ _),
    ← sum_half E hloop fun x => (hdeg x).1]
  refine sum_congr rfl fun x _ => slots_fiber E k x ?_
  have := (hdeg x).2
  omega

/-- Count 1 (Hall): every edge gets its own slot at one of its endpoints. -/
theorem hall_slots (E : Finset (Sym2 V)) (k : ℕ) (hloop : ∀ x, s(x, x) ∉ E)
    (hdeg : ∀ x, Even (E.filter fun e => x ∈ e).card ∧ (E.filter fun e => x ∈ e).card ≤ 2 * k) :
    ∃ f : E → V × ℕ, Function.Injective f ∧
      ∀ e, f e ∈ (slots E k).filter fun p => p.1 ∈ e.1 := by
  apply (all_card_le_biUnion_card_iff_exists_injective _).1
  intro s
  set B := s.map (Function.Embedding.subtype (· ∈ E)) with hB
  have hBE : B ⊆ E := by
    intro e he
    rw [hB, mem_map] at he
    obtain ⟨e', -, rfl⟩ := he
    exact e'.2
  have hsh := sum_inc_card B (fun x hx => hloop x (hBE hx))
  have hBc : B.card = s.card := card_map _
  set U := s.biUnion fun e => (slots E k).filter fun p => p.1 ∈ e.1 with hU
  have key : ∀ x, (B.filter fun e => x ∈ e).card ≤ 2 * (U.filter fun p => p.1 = x).card := by
    intro x
    by_cases h0 : (B.filter fun e => x ∈ e).card = 0
    · rw [h0]
      exact Nat.zero_le _
    obtain ⟨e, he⟩ := card_ne_zero.1 h0
    rw [mem_filter, hB, mem_map] at he
    obtain ⟨⟨e', hs, rfl⟩, hxe⟩ := he
    have sub : ((slots E k).filter fun p => p.1 = x) ⊆ U.filter fun p => p.1 = x := by
      intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨mem_biUnion.2 ⟨e', hs, mem_filter.2 ⟨hp.1, ?_⟩⟩, hp.2⟩
      rw [hp.2]
      exact hxe
    have c1 := card_le_card sub
    rw [slots_fiber E k x (by have := (hdeg x).2; omega)] at c1
    have c2 : (B.filter fun e => x ∈ e).card ≤ (E.filter fun e => x ∈ e).card :=
      card_le_card (filter_subset_filter _ hBE)
    have c3 := Nat.two_mul_div_two_of_even (hdeg x).1
    omega
  have tot := card_eq_sum_card_fiberwise (f := Prod.fst) (s := U) (t := univ)
    (fun p _ => mem_univ _)
  have := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) => key x
  rw [← mul_sum, ← tot, hsh, hBc] at this
  omega

/-- The Hall matching is onto the slots (both counts are `|E|`). -/
theorem hall_slots_onto (E : Finset (Sym2 V)) (k : ℕ) (hloop : ∀ x, s(x, x) ∉ E)
    (hdeg : ∀ x, Even (E.filter fun e => x ∈ e).card ∧ (E.filter fun e => x ∈ e).card ≤ 2 * k) :
    ∃ f : E → V × ℕ, Function.Injective f ∧
      (∀ e, f e ∈ (slots E k).filter fun p => p.1 ∈ e.1) ∧ univ.image f = slots E k := by
  obtain ⟨f, finj, hf⟩ := hall_slots E k hloop hdeg
  refine ⟨f, finj, hf, eq_of_subset_of_card_le ?_ ?_⟩
  · intro p hp
    obtain ⟨e, -, rfl⟩ := mem_image.1 hp
    exact (mem_filter.1 (hf e)).1
  · rw [card_image_of_injective _ finj, card_univ, Fintype.card_coe, card_slots E k hloop hdeg]

/-- The checked endpoint assignment: a tail `T e ∈ e` for every edge with exactly `D x / 2`
edges having tail `x`. -/
theorem exists_tail (E : Finset (Sym2 V)) (k : ℕ) (hloop : ∀ x, s(x, x) ∉ E)
    (hdeg : ∀ x, Even (E.filter fun e => x ∈ e).card ∧ (E.filter fun e => x ∈ e).card ≤ 2 * k) :
    ∃ T : Sym2 V → V, (∀ e ∈ E, T e ∈ e) ∧
      ∀ x, (E.filter fun e => T e = x).card = (E.filter fun e => x ∈ e).card / 2 := by
  obtain ⟨f, finj, hf⟩ := hall_slots E k hloop hdeg
  let T : Sym2 V → V := fun e => if h : e ∈ E then (f ⟨e, h⟩).1 else (Quot.out e).1
  have hTf : ∀ e (h : e ∈ E), T e = (f ⟨e, h⟩).1 := fun e h => by simp only [T, dite_eq_left h]
  refine ⟨T, fun e he => ?_, fun x => ?_⟩
  · rw [hTf e he]
    exact (mem_filter.1 (hf ⟨e, he⟩)).2
  have bound : ∀ x, (E.filter fun e => T e = x).card ≤ (E.filter fun e => x ∈ e).card / 2 := by
    intro x
    rw [← slots_fiber E k x (by have := (hdeg x).2; omega)]
    let g : Sym2 V → V × ℕ := fun e => if h : e ∈ E then f ⟨e, h⟩ else (x, 0)
    have hg : ∀ e (h : e ∈ E), g e = f ⟨e, h⟩ := fun e h => by simp only [g, dite_eq_left h]
    apply card_le_card_of_injOn g
    · intro e he
      rw [mem_coe, mem_filter] at he
      rw [mem_coe, mem_filter, hg e he.1]
      refine ⟨(mem_filter.1 (hf ⟨e, he.1⟩)).1, ?_⟩
      rw [← hTf e he.1]
      exact he.2
    · intro e he e' he' h
      rw [mem_coe, mem_filter] at he he'
      rw [hg e he.1, hg e' he'.1] at h
      exact congrArg Subtype.val (finj h)
  have tot : ∑ x, (E.filter fun e => T e = x).card = ∑ x, (E.filter fun e => x ∈ e).card / 2 := by
    rw [sum_half E hloop fun x => (hdeg x).1,
      ← card_eq_sum_card_fiberwise (f := T) (t := univ) (fun e _ => mem_univ _)]
  exact (sum_eq_sum_iff_of_le fun x _ => bound x).1 tot x (mem_univ x)

/-- Orient each edge out of its tail. -/
def arcs (E : Finset (Sym2 V)) (T : Sym2 V → V) (x y : V) : ℕ :=
  if s(x, y) ∈ E ∧ T s(x, y) = x then 1 else 0

theorem nbr_card (E : Finset (Sym2 V)) (x : V) (Q : Sym2 V → Prop) [DecidablePred Q] :
    (univ.filter fun y => s(x, y) ∈ E ∧ Q s(x, y)).card = (E.filter fun e => x ∈ e ∧ Q e).card := by
  apply card_nbij (fun y => s(x, y))
  · intro y hy
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hy.1, Sym2.mem_mk_left _ _, hy.2⟩
  · intro y _ z _ h
    exact Sym2.congr_right.1 h
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq] at he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 he.2.1
    exact ⟨y, by simp [he.1, he.2.2], rfl⟩

omit [Fintype V] in
theorem arcs_diag (E : Finset (Sym2 V)) (T : Sym2 V → V) (hloop : ∀ x, s(x, x) ∉ E) (x : V) :
    arcs E T x x = 0 := by
  simp [arcs, hloop x]

omit [Fintype V] in
theorem arcs_edge (E : Finset (Sym2 V)) (T : Sym2 V → V) (hT : ∀ e ∈ E, T e ∈ e) (x y : V)
    (hxy : x ≠ y) : arcs E T x y + arcs E T y x = if s(x, y) ∈ E then 1 else 0 := by
  unfold arcs
  rw [show s(y, x) = s(x, y) from Sym2.eq_swap]
  by_cases h : s(x, y) ∈ E
  · rcases Sym2.mem_iff.1 (hT _ h) with h1 | h1 <;> simp [h, h1, hxy, hxy.symm]
  · simp [h]

theorem arcs_out (E : Finset (Sym2 V)) (T : Sym2 V → V) (hT : ∀ e ∈ E, T e ∈ e) (x : V) :
    ∑ y, arcs E T x y = (E.filter fun e => T e = x).card := by
  unfold arcs
  rw [← card_filter, nbr_card E x (fun e => T e = x)]
  congr 1
  exact filter_congr fun e he => ⟨fun h => h.2, fun h => ⟨h ▸ hT e he, h⟩⟩

theorem arcs_in (E : Finset (Sym2 V)) (T : Sym2 V → V) (hloop : ∀ x, s(x, x) ∉ E)
    (hT : ∀ e ∈ E, T e ∈ e) (x : V) :
    ∑ y, arcs E T y x =
      (E.filter fun e => x ∈ e).card - (E.filter fun e => T e = x).card := by
  have hsw : ∀ y, arcs E T y x = if s(x, y) ∈ E ∧ ¬ T s(x, y) = x then 1 else 0 := by
    intro y
    unfold arcs
    rw [show s(y, x) = s(x, y) from Sym2.eq_swap]
    by_cases h : s(x, y) ∈ E
    · have hxy : x ≠ y := by
        rintro rfl
        exact hloop x h
      rcases Sym2.mem_iff.1 (hT _ h) with h1 | h1 <;> simp [h, h1, hxy, hxy.symm]
    · simp [h]
  simp only [hsw]
  rw [← card_filter, nbr_card E x (fun e => ¬ T e = x)]
  have hs := card_filter_add_card_filter_not (s := E.filter fun e => x ∈ e)
    (fun e => T e = x)
  rw [filter_filter, filter_filter] at hs
  have h2 : (E.filter fun e => x ∈ e ∧ T e = x) = E.filter fun e => T e = x :=
    filter_congr fun e he => ⟨fun h => h.2, fun h => ⟨h ▸ hT e he, h⟩⟩
  rw [h2] at hs
  omega

/-- Splitting: an even loopless edge set with all degrees `≤ 2k` splits into `k` parts, every
vertex meeting `0` or `2` edges of each part (empty parts allowed). -/
theorem parts_of_even (E : Finset (Sym2 V)) (k : ℕ) (hloop : ∀ x, s(x, x) ∉ E)
    (hdeg : ∀ x, Even (E.filter fun e => x ∈ e).card ∧ (E.filter fun e => x ∈ e).card ≤ 2 * k) :
    ∃ P : Fin k → Finset (Sym2 V),
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      univ.biUnion P = E ∧
      ∀ i x, ((P i).filter fun e => x ∈ e).card = 0 ∨
        ((P i).filter fun e => x ∈ e).card = 2 := by
  obtain ⟨T, hT, hfib⟩ := exists_tail E k hloop hdeg
  have hout : ∀ x, ∑ y, arcs E T x y = (E.filter fun e => x ∈ e).card / 2 := fun x => by
    rw [arcs_out E T hT x, hfib x]
  have hin : ∀ x, ∑ y, arcs E T y x = (E.filter fun e => x ∈ e).card / 2 := fun x => by
    rw [arcs_in E T hloop hT x, hfib x]
    have := Nat.two_mul_div_two_of_even (hdeg x).1
    omega
  refine parts_of_arcs E k (arcs E T) (arcs_diag E T hloop) (arcs_edge E T hT) hloop
    (fun x => by rw [hin x, hout x]) (fun x => ?_)
  rw [hout x]
  have := (hdeg x).2
  omega

end OddReg
