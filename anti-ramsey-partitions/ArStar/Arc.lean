module

public import ArStar.Defs

@[expose] public section

/-! Arcs of a cyclic order. `pos s x` is the distance from `s` to `x` going round. -/

namespace ArStar

open Finset

variable {n : ℕ}

def pos (s x : Fin n) : ℕ := if s.val ≤ x.val then x.val - s.val else x.val + n - s.val

def arc (s : Fin n) (a : ℕ) : Finset (Fin n) := univ.filter fun x => pos s x < a

@[simp] lemma mem_arc {s x : Fin n} {a : ℕ} : x ∈ arc s a ↔ pos s x < a := by simp [arc]

lemma pos_lt (s x : Fin n) : pos s x < n := by
  have := s.2; have := x.2
  unfold pos; split_ifs <;> omega

@[simp] lemma pos_self (s : Fin n) : pos s s = 0 := by simp [pos]

lemma pos_add (s t x : Fin n) : pos s x = pos s t + pos t x ∨ pos s x + n = pos s t + pos t x := by
  have := s.2; have := x.2; have := t.2
  unfold pos; split_ifs <;> omega

lemma pos_inj {s x y : Fin n} (h : pos s x = pos s y) : x = y := by
  have := s.2; have := x.2; have := y.2
  apply Fin.ext
  unfold pos at h; split_ifs at h <;> omega

lemma exists_pos (s : Fin n) {p : ℕ} (hp : p < n) : ∃ x : Fin n, pos s x = p := by
  have := s.2
  by_cases h : s.val + p < n
  · refine ⟨⟨s.val + p, h⟩, ?_⟩
    unfold pos; simp
  · refine ⟨⟨s.val + p - n, by omega⟩, ?_⟩
    unfold pos; simp only; split_ifs <;> omega

lemma card_arc (s : Fin n) {a : ℕ} (ha : a ≤ n) : (arc s a).card = a := by
  have : (arc s a).card = (range a).card := by
    refine card_bij (fun x _ => pos s x) ?_ ?_ ?_
    · intro x hx; simpa using hx
    · intro x _ y _ h; exact pos_inj h
    · intro p hp
      rw [mem_range] at hp
      obtain ⟨x, hx⟩ := exists_pos s (hp.trans_le ha)
      exact ⟨x, by simpa [hx] using hp, hx⟩
  rw [this, card_range]

lemma arc_inj {a : ℕ} (h0 : 0 < a) (han : a < n) {s t : Fin n} (h : arc s a = arc t a) : s = t := by
  by_contra hne
  have h1 : s ∈ arc t a := by rw [← h]; simpa using h0
  rw [mem_arc] at h1
  have h2 : pos t s ≠ 0 := by
    intro h; exact hne (pos_inj (s := t) (by rw [h, pos_self]))
  obtain ⟨x, hx⟩ := exists_pos t (show pos t s - 1 < n by have := pos_lt t s; omega)
  have h3 : x ∈ arc s a := by rw [h, mem_arc, hx]; omega
  rw [mem_arc] at h3
  have := pos_add t s x
  omega

/-- The complement of an arc is an arc. -/
lemma compl_arc (s : Fin n) {a : ℕ} (ha : a < n) : ∃ t, (arc s a)ᶜ = arc t (n - a) := by
  obtain ⟨t, ht⟩ := exists_pos s ha
  refine ⟨t, ?_⟩
  ext x
  rw [mem_compl, mem_arc, mem_arc]
  have := pos_add s t x
  have := pos_lt t x
  have := pos_lt s x
  omega

/-- `A` is an arc. -/
def IsArc (A : Finset (Fin n)) : Prop := ∃ s, A = arc s A.card

noncomputable instance : DecidablePred (IsArc (n := n)) := fun _ => Classical.propDecidable _

lemma isArc_arc (s : Fin n) {a : ℕ} (ha : a ≤ n) : IsArc (arc s a) := ⟨s, by rw [card_arc s ha]⟩

lemma IsArc.compl {A : Finset (Fin n)} (h : IsArc A) (hA : A ≠ univ) : IsArc Aᶜ := by
  obtain ⟨s, hs⟩ := h
  have hlt : A.card < n := by
    have := card_lt_card (ssubset_univ_iff.2 hA)
    simpa using this
  obtain ⟨t, ht⟩ := compl_arc s hlt
  rw [← hs] at ht
  refine ⟨t, ?_⟩
  rw [card_compl, Fintype.card_fin]; exact ht

lemma card_arcs {a : ℕ} (h0 : 0 < a) (han : a < n) :
    n ≤ ((powersetCard a (univ : Finset (Fin n))).filter IsArc).card := by
  have : ((univ : Finset (Fin n)).image fun s => arc s a).card = n := by
    rw [card_image_of_injective _ fun s t h => arc_inj h0 han h]; simp
  refine this.ge.trans (card_le_card ?_)
  intro A hA
  simp only [mem_image, mem_univ, true_and] at hA
  obtain ⟨s, rfl⟩ := hA
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨card_arc s han.le, isArc_arc s han.le⟩

/-- Ordered pairs of disjoint sets of given sizes. -/
def dpairs (n a e : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter fun q => q.1.card = a ∧ q.2.card = e ∧ Disjoint q.1 q.2

lemma card_arc_pairs {a e : ℕ} (h0 : 0 < a) (h1 : 0 < e) (hae : a + e ≤ n) :
    ((dpairs n a e).filter fun q => IsArc q.1 ∧ IsArc q.2).card ≤ n * (n - a - e + 1) := by
  let g : Fin n × ℕ → Finset (Fin n) × Finset (Fin n) := fun q =>
    (arc q.1 a, if h : a + q.2 < n then arc (exists_pos q.1 h).choose e else ∅)
  have hsub : ((dpairs n a e).filter fun q => IsArc q.1 ∧ IsArc q.2) ⊆
      ((univ : Finset (Fin n)) ×ˢ range (n - a - e + 1)).image g := by
    rintro ⟨A, E⟩ hq
    simp only [dpairs, mem_filter, mem_univ, true_and] at hq
    obtain ⟨⟨hA, hE, hd⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩ := hq
    rw [hA] at hs; rw [hE] at ht
    subst hs; subst ht
    rw [Finset.disjoint_left] at hd
    have h2 : ¬ pos s t < a := fun h => hd (mem_arc.2 h) (by simpa using h1)
    have h3 : ¬ pos t s < e := fun h => hd (by simpa using h0) (mem_arc.2 h)
    have h4 := pos_add s t s
    rw [pos_self] at h4
    have h5 := pos_lt s t
    have hlt : a + (pos s t - a) < n := by omega
    refine mem_image.2 ⟨(s, pos s t - a), ?_, ?_⟩
    · simp only [mem_product, mem_univ, true_and, mem_range]; omega
    · simp only [g]
      rw [dite_eq_left hlt]
      have hc := (exists_pos s hlt).choose_spec
      have : (exists_pos s hlt).choose = t := pos_inj (s := s) (by rw [hc]; omega)
      rw [this]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, card_range]; simp

/-- A pairwise crossing family of arcs of size at most `k < n/2` has at most as many members as
the size of each of its members (Katona). -/
lemma cross_card {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 2 * k < n) (J : Finset ι)
    (s : ι → Fin n) (a : ι → ℕ) (h0 : ∀ j ∈ J, 0 < a j) (h1 : ∀ j ∈ J, a j ≤ k)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ Disjoint (arc (s i) (a i)) (arc (s j) (a j)))
    (hn : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ arc (s i) (a i) ⊆ arc (s j) (a j)) {z : ι}
    (hz : z ∈ J) (hmin : ∀ j ∈ J, a z ≤ a j) : J.card ≤ a z := by
  let p : ι → ℕ := fun j =>
    if pos (s z) (s j) < a z then pos (s z) (s j) else pos (s z) (s j) + a j - n
  have hz0 := h0 z hz
  have hzk := h1 z hz
  have hp : ∀ j ∈ J.erase z, 1 ≤ p j ∧ p j ≤ a z - 1 ∧
      (a z ≤ pos (s z) (s j) → n < pos (s z) (s j) + a j) := by
    intro j hj
    obtain ⟨hjz, hjJ⟩ := mem_erase.1 hj
    have hle := hmin j hjJ
    have hnd := hd z hz j hjJ hjz.symm
    have hns := hn z hz j hjJ hjz.symm
    have hjk := h1 j hjJ
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hx1, hx2⟩ := hnd
    rw [mem_arc] at hx1 hx2
    have hx := pos_add (s z) (s j) x
    by_cases ht : pos (s z) (s j) < a z
    · have : p j = pos (s z) (s j) := ite_eq_left ht
      rw [this]
      refine ⟨?_, by omega, by omega⟩
      by_contra h
      apply hns
      intro y hy
      rw [mem_arc] at hy ⊢
      have := pos_add (s z) (s j) y
      have := pos_lt (s j) y
      omega
    · have hpe : p j = pos (s z) (s j) + a j - n := ite_eq_right ht
      rw [hpe]
      have hlt := pos_lt (s z) (s j)
      refine ⟨by omega, ?_, by omega⟩
      by_contra h
      apply hns
      intro y hy
      rw [mem_arc] at hy ⊢
      have := pos_add (s z) (s j) y
      have := pos_lt (s j) y
      omega
  have hinj : Set.InjOn p (J.erase z : Finset ι) := by
    intro i hi j hj hij
    rw [mem_coe] at hi hj
    by_contra hne
    obtain ⟨i1, i2, i3⟩ := hp i hi
    obtain ⟨j1, j2, j3⟩ := hp j hj
    have hiJ := (mem_erase.1 hi).2
    have hjJ := (mem_erase.1 hj).2
    have hik := h1 i hiJ
    have hjk := h1 j hjJ
    -- one starts where the other ends
    have key : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → a i ≤ k → a j ≤ k →
        pos (s z) (s j) < n → pos (s z) (s i) + n = pos (s z) (s j) + a j →
        pos (s z) (s i) < pos (s z) (s j) → False := by
      intro i hi j hj hne hik hjk _ he hlt
      apply hd i hi j hj hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_arc] at hx hx'
      have e1 := pos_add (s z) (s j) (s i)
      have e2 := pos_add (s j) (s i) x
      have := pos_lt (s j) (s i)
      omega
    have li := pos_lt (s z) (s i)
    have lj := pos_lt (s z) (s j)
    by_cases ti : pos (s z) (s i) < a z <;> by_cases tj : pos (s z) (s j) < a z
    · have ei : p i = pos (s z) (s i) := ite_eq_left ti
      have ej : p j = pos (s z) (s j) := ite_eq_left tj
      have hs : s i = s j := pos_inj (s := s z) (by omega)
      rcases le_total (a i) (a j) with h | h
      · apply hn i hiJ j hjJ hne
        intro y hy; rw [mem_arc] at hy ⊢; rw [← hs]; omega
      · apply hn j hjJ i hiJ (Ne.symm hne)
        intro y hy; rw [mem_arc] at hy ⊢; rw [hs]; omega
    · have ei : p i = pos (s z) (s i) := ite_eq_left ti
      have ej : p j = pos (s z) (s j) + a j - n := ite_eq_right tj
      have := j3 (by omega)
      exact key i hiJ j hjJ hne hik hjk lj (by omega) (by omega)
    · have ei : p i = pos (s z) (s i) + a i - n := ite_eq_right ti
      have ej : p j = pos (s z) (s j) := ite_eq_left tj
      have := i3 (by omega)
      exact key j hjJ i hiJ (Ne.symm hne) hjk hik li (by omega) (by omega)
    · have ei : p i = pos (s z) (s i) + a i - n := ite_eq_right ti
      have ej : p j = pos (s z) (s j) + a j - n := ite_eq_right tj
      have := i3 (by omega)
      have := j3 (by omega)
      have key2 : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → a i ≤ a j →
          pos (s z) (s i) + a i = pos (s z) (s j) + a j → pos (s z) (s i) < n → False := by
        intro i hi j hj hne hle he hlt
        apply hn i hi j hj hne
        intro y hy
        rw [mem_arc] at hy ⊢
        have e1 := pos_add (s z) (s j) (s i)
        have e2 := pos_add (s j) (s i) y
        have := pos_lt (s j) (s i)
        have := pos_lt (s j) y
        omega
      rcases le_total (a i) (a j) with h | h
      · exact key2 i hiJ j hjJ hne h (by omega) li
      · exact key2 j hjJ i hiJ (Ne.symm hne) h (by omega) lj
  have hcard : (J.erase z).card ≤ a z - 1 := by
    have : (J.erase z).card ≤ (Icc 1 (a z - 1)).card := by
      refine card_le_card_of_injOn p ?_ hinj
      intro j hj
      obtain ⟨h1, h2, -⟩ := hp j hj
      simp [h1, h2]
    simpa using this
  rw [card_erase_of_mem hz] at hcard; omega

/-- Pairwise crossing arcs of size at most `k < n/2` (Katona). -/
lemma cross_sum {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 2 * k < n) (J : Finset ι)
    (s : ι → Fin n) (a : ι → ℕ) (h0 : ∀ j ∈ J, 0 < a j) (h1 : ∀ j ∈ J, a j ≤ k)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ Disjoint (arc (s i) (a i)) (arc (s j) (a j)))
    (hn : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ arc (s i) (a i) ⊆ arc (s j) (a j)) :
    ∑ j ∈ J, (1 : ℚ) / a j ≤ 1 := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp
  obtain ⟨z, hz, hmin⟩ := exists_min_image J a hJ
  have hz0 := h0 z hz
  have hJc : J.card ≤ a z := cross_card hk J s a h0 h1 hd hn hz hmin
  have hzq : (0 : ℚ) < a z := by exact_mod_cast hz0
  calc ∑ j ∈ J, (1 : ℚ) / a j ≤ ∑ _j ∈ J, (1 : ℚ) / a z := by
        refine sum_le_sum fun j hj => ?_
        exact one_div_le_one_div_of_le hzq (by exact_mod_cast hmin j hj)
    _ = J.card / a z := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 1 := by rw [div_le_one hzq]; exact_mod_cast hJc

end ArStar
