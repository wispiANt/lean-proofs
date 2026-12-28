module

import Mathlib.Data.Int.CardIntervalMod
public import Joined.Mean.CellBounds

@[expose] public section

/-! The two rows of a pair leaf receive the same number of designated labels, except in at most two
leaves. Here the leaves are intervals of rows (`NodeIntervals`). -/

open Finset Window WindowTree Window.Pairs
open scoped BigOperators

namespace WindowLocal

/-- A single row of `C` receives `⌊s/|C|⌋` or `⌊s/|C|⌋ + 1` of `s` labels: one more exactly in the first
`s % |C|` positions. -/
theorem slots_single {N s : ℕ} (label : Fin s ↪ Fin N) (C : Finset ℕ) (p : Fin C.card) :
    (nodeSlots label C {C.orderEmbOfFin rfl p}).card =
      s / C.card + if p.val < s % C.card then 1 else 0 := by
  classical
  have hb : 0 < C.card := p.pos
  have h1 : (univ.filter fun j : Fin s => ∃ h : 0 < C.card,
      C.orderEmbOfFin rfl ⟨j.val % C.card, Nat.mod_lt _ h⟩ ∈ ({C.orderEmbOfFin rfl p} : Finset ℕ)) =
      univ.filter fun j : Fin s => j.val ≡ p.val [MOD C.card] := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hb, exists_true_left,
      EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt p.isLt]
  unfold nodeSlots
  have h2 : (univ.filter fun j : Fin s => j.val ≡ p.val [MOD C.card]).map Fin.valEmbedding =
      (range s).filter fun j => j ≡ p.val [MOD C.card] := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ ⟨i.isLt, hi⟩, fun ⟨hj, hi⟩ => ⟨⟨j, hj⟩, hi, rfl⟩⟩
  rw [card_map, h1, ← card_map Fin.valEmbedding, h2, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card _ hb, Nat.mod_eq_of_lt p.isLt]

/-- Two rows of a part with different numbers: the earlier one is below the threshold. -/
theorem exists_threshold {N s : ℕ} (label : Fin s ↪ Fin N) (C : Finset ℕ) :
    ∃ big : ℕ → Prop, (∀ x ∈ C, ∀ y ∈ C, x ≤ y → big y → big x) ∧
      ∀ x ∈ C, ∀ y ∈ C, (big x ↔ big y) →
        (nodeSlots label C {x}).card = (nodeSlots label C {y}).card := by
  classical
  have hx (x) (hx : x ∈ C) : ∃ p, C.orderEmbOfFin rfl p = x := by
    have : x ∈ Set.range (C.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
    exact this
  refine ⟨fun x => ∃ p : Fin C.card, C.orderEmbOfFin rfl p = x ∧ p.val < s % C.card, ?_, ?_⟩
  · intro x hx' y hy hxy ⟨q, hq, hq'⟩
    obtain ⟨p, rfl⟩ := hx x hx'
    refine ⟨p, rfl, lt_of_le_of_lt ?_ hq'⟩
    rw [← hq] at hxy
    exact (C.orderEmbOfFin rfl).le_iff_le.mp hxy
  · intro x hx' y hy h
    obtain ⟨p, rfl⟩ := hx x hx'
    obtain ⟨q, rfl⟩ := hx y hy
    have e (p : Fin C.card) : (∃ q : Fin C.card, C.orderEmbOfFin rfl q = C.orderEmbOfFin rfl p ∧
        q.val < s % C.card) ↔ p.val < s % C.card := by
      simp only [EmbeddingLike.apply_eq_iff_eq, exists_eq_left]
    dsimp only at h
    rw [e, e] at h
    rw [slots_single, slots_single]
    simp only [h]

/-- At most one leaf inside `C` crosses a threshold. -/
theorem crossing_card {B C : Finset ℕ} {V : Finset RowVertex} (hC : C ⊆ B)
    (hint : NodeIntervals B V)
    (hone : ∀ i ∈ V, ∀ j ∈ V, ∀ x, x ∈ i.1 → x ∈ j.1 → i = j) (big : ℕ → Prop)
    (hbig : ∀ x ∈ C, ∀ y ∈ C, x ≤ y → big y → big x) [DecidablePred fun i : RowVertex =>
      i.1 ⊆ C ∧ ∃ x ∈ i.1, ∃ y ∈ i.1, big x ∧ ¬ big y] :
    (V.filter fun i => i.1 ⊆ C ∧ ∃ x ∈ i.1, ∃ y ∈ i.1, big x ∧ ¬ big y).card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => ?_
  obtain ⟨hi, hiC, x, hx, y, hy, h1, h2⟩ := mem_filter.mp hi
  obtain ⟨hj, hjC, x', hx', y', hy', h1', h2'⟩ := mem_filter.mp hj
  have lt {u v : ℕ} (hu : u ∈ C) (hv : v ∈ C) (h : big u) (h' : ¬ big v) : u ≤ v := by
    by_contra hh
    exact h' (hbig v hv u hu (by omega) h)
  rcases le_total x x' with h | h
  · exact hone i hi j hj x' (hint i hi x hx y hy x' (hC (hjC hx')) h (lt (hjC hx') (hiC hy) h1' h2)) hx'
  · exact hone i hi j hj x hx (hint j hj x' hx' y' hy' x (hC (hiC hx)) h (lt (hiC hx) (hjC hy') h1 h2'))

theorem leaf_unique {V : Finset RowVertex} {B : Finset ℕ}
    (h : ∀ f : ℕ → ℝ, (∑ j ∈ V, ∑ x ∈ j.1, f x) = ∑ x ∈ B, f x) :
    ∀ i ∈ V, ∀ j ∈ V, ∀ x, x ∈ i.1 → x ∈ j.1 → i = j := by
  classical
  intro i hi j hj x hx hx'
  by_contra hne
  have h1 := h fun y => if y = x then 1 else 0
  have h2 : ∑ y ∈ B, (if y = x then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  have h3 : ∑ k ∈ ({i, j} : Finset RowVertex), (∑ y ∈ k.1, if y = x then (1:ℝ) else 0) ≤
      ∑ k ∈ V, ∑ y ∈ k.1, if y = x then (1:ℝ) else 0 :=
    sum_le_sum_of_subset_of_nonneg (by simp [insert_subset_iff, hi, hj])
      fun k _ _ => sum_nonneg fun y _ => by split_ifs <;> norm_num
  rw [sum_pair hne, sum_ite_eq', sum_ite_eq', ite_eq_left hx, ite_eq_left hx'] at h3
  linarith

variable {a : Parameters} {b : Split a} {D : WindowMean.Design b} {X : WindowMean.Parts b}
  {F : Family a.n} {p : PrecisionScore a.n} {k : WindowMean.Constants}

/-- The rows of the leaf receive the same number of designated labels. -/
def SameSlots (t : WindowMean.Tree D X F p k) (i : RowVertex) : Prop :=
  ∀ x ∈ i.1, ∀ y ∈ i.1, (t.recipients {x}).card = (t.recipients {y}).card

open Classical in
/-- **All but a bounded number of leaves are pairs with equal sizes.** -/
theorem many_equal_pairs {t : WindowMean.Tree D X F p k} (h : t.Good) (hr : 16 ≤ a.r)
    (hq : 20 ≤ a.r / k.Q) :
    a.r ≤ 4 * (t.leaves.filter fun i => i.1.card = 2 ∧ SameSlots t i).card := by
  obtain ⟨hdis, huni, h3, h4⟩ := WindowMean.root_split h hr hq
  set A := (t.left t.root).1
  set B := (t.right t.root).1
  have hint : NodeIntervals (range a.r) t.leaves := h.layout.2.2.2.2.2.2.2
  have hone := leaf_unique h.sum_leaves
  have hroot : t.root ∈ t.internal := by
    by_contra hn
    have hv : t.root ∉ t.leaves := fun hv => by
      have := (h.layout.2.1 _ hv).1
      simp only [WindowMean.Tree.root, card_range] at this
      omega
    have := h.layout.2.2.2.2.2.2.1 fun i => if i = t.root then 1 else 0
    rw [sum_ite_eq', sum_ite_eq', ite_eq_right hn, ite_eq_right hv, ite_eq_left rfl] at this
    have h₀ : 0 ≤ ∑ i ∈ t.internal, ((if t.left i = t.root then (1:ℝ) else 0) +
        if t.right i = t.root then 1 else 0) :=
      sum_nonneg fun i _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    linarith
  have hside (i) (hi : i ∈ t.leaves) : i.1 ⊆ A ∨ i.1 ⊆ B := by
    refine node_layout_side h.layout hroot i (mem_union_right _ hi) fun e => ?_
    have := (h.layout.2.1 _ hi).1
    rw [e] at this
    simp only [WindowMean.Tree.root, card_range] at this
    omega
  obtain ⟨big, hb1, hb2⟩ := exists_threshold D.label A
  obtain ⟨big', hb1', hb2'⟩ := exists_threshold D.label B
  have c1 := crossing_card (B := range a.r) (by rw [← huni]; exact subset_union_left) hint hone big hb1
  have c2 := crossing_card (B := range a.r) (by rw [← huni]; exact subset_union_right) hint hone big' hb1'
  have hz (C : Finset ℕ) (hC : C = A ∨ C = B) (x) (hx : x ∈ C) :
      t.recipients {x} = nodeSlots D.label C {x} := by
    unfold WindowMean.Tree.recipients nodeRecipients
    rcases hC with rfl | rfl
    · rw [ite_eq_left (singleton_subset_iff.mpr hx)]
    · rw [ite_eq_right fun hh => disjoint_left.mp hdis (singleton_subset_iff.mp hh) hx]
  have good (C : Finset ℕ) (hC : C = A ∨ C = B) (big : ℕ → Prop)
      (hb2 : ∀ x ∈ C, ∀ y ∈ C, (big x ↔ big y) →
        (nodeSlots D.label C {x}).card = (nodeSlots D.label C {y}).card) (i : RowVertex)
      (hi : i.1 ⊆ C) (hn : ¬ (i.1 ⊆ C ∧ ∃ x ∈ i.1, ∃ y ∈ i.1, big x ∧ ¬ big y)) : SameSlots t i := by
    intro x hx y hy
    rw [hz C hC x (hi hx), hz C hC y (hi hy)]
    refine hb2 x (hi hx) y (hi hy) ?_
    push Not at hn
    exact ⟨hn hi x hx y hy, hn hi y hy x hx⟩
  -- the pairs
  have hcount : t.leaves.filter (fun i => i.1.card = 2) ⊆
      (t.leaves.filter fun i => i.1.card = 2 ∧ SameSlots t i) ∪
        ((t.leaves.filter fun i => i.1 ⊆ A ∧ ∃ x ∈ i.1, ∃ y ∈ i.1, big x ∧ ¬ big y) ∪
        (t.leaves.filter fun i => i.1 ⊆ B ∧ ∃ x ∈ i.1, ∃ y ∈ i.1, big' x ∧ ¬ big' y)) := by
    intro i hi
    obtain ⟨hi, hc⟩ := mem_filter.mp hi
    by_cases h1 : i.1 ⊆ A ∧ ∃ x ∈ i.1, ∃ y ∈ i.1, big x ∧ ¬ big y
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi, h1⟩))
    by_cases h2 : i.1 ⊆ B ∧ ∃ x ∈ i.1, ∃ y ∈ i.1, big' x ∧ ¬ big' y
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi, h2⟩))
    refine mem_union_left _ (mem_filter.mpr ⟨hi, hc, ?_⟩)
    rcases hside i hi with hs | hs
    · exact good A (Or.inl rfl) big hb2 i hs h1
    · exact good B (Or.inr rfl) big' hb2' i hs h2
  have hc := (card_le_card hcount).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have h3' := h.layout.2.2.2.1
  have hs : (a.r : ℝ) = 2 * (t.leaves.filter fun i => i.1.card = 2).card +
      3 * (t.leaves.filter fun i => i.1.card = 3).card := by
    have h5 := h.sum_leaves fun _ => 1
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h5
    rw [← h5, card_filter, card_filter]
    push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rcases (h.layout.2.1 i hi).1 with h6 | h6 <;> simp [h6]
  have hs' : a.r = 2 * (t.leaves.filter fun i => i.1.card = 2).card +
      3 * (t.leaves.filter fun i => i.1.card = 3).card := by exact_mod_cast hs
  rw [h3'] at hs'
  have : a.r % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

/-- Choice of a leaf by averaging, then of the outcomes by Markov's inequality. -/
theorem choose_leaf {ι Ω : Type*} [Fintype Ω] (V E : Finset ι) (hE : E ⊆ V) (mass : Ω → ℝ)
    (hm : ∀ x, 0 ≤ mass x) (G : ι → Ω → ℝ) (hG : ∀ i ∈ V, ∀ x, 0 ≤ G i x) {r : ℕ} (hr : 0 < r)
    (hc : r ≤ 4 * E.card) {η : ℝ} (h : (∑ i ∈ V, ∑ x, mass x * G i x) / r ≤ η) :
    ∃ i ∈ E, ∑ x, mass x * G i x ≤ 4 * η := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hc' : (r:ℝ) ≤ 4 * E.card := by exact_mod_cast hc
  have hE0 : E.Nonempty := card_pos.mp (by omega)
  have hE' : (0:ℝ) < E.card := by exact_mod_cast hE0.card_pos
  have hη : 0 ≤ η := le_trans (div_nonneg (sum_nonneg fun i hi => sum_nonneg fun x _ =>
    mul_nonneg (hm x) (hG i hi x)) hr'.le) h
  rw [div_le_iff₀ hr'] at h
  have h1 : ∑ i ∈ E, ∑ x, mass x * G i x ≤ ∑ i ∈ E, 4 * η := by
    refine (sum_le_sum_of_subset_of_nonneg hE fun i hi _ => sum_nonneg fun x _ =>
      mul_nonneg (hm x) (hG i hi x)).trans (h.trans ?_)
    rw [sum_const, nsmul_eq_mul]
    nlinarith
  exact exists_le_of_sum_le hE0 h1

open Classical in
theorem mass_markov {Ω : Type*} [Fintype Ω] (mass G : Ω → ℝ) (hm : ∀ x, 0 ≤ mass x)
    (hG : ∀ x, 0 ≤ G x) {η l : ℝ} (hl : 0 < l) (h : ∑ x, mass x * G x ≤ η) :
    ∑ x with l < G x, mass x ≤ η / l := by
  rw [le_div_iff₀ hl, sum_mul]
  refine le_trans ?_ h
  refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le (hm x)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => mul_nonneg (hm x) (hG x)

end WindowLocal
