module

public import SarvateZhang.Cyclic

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

section
variable {V W : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [DecidableEq W]

private theorem ite_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℕ) else 0) = if Q then 1 else 0 := by
  by_cases hq : Q
  · rw [ite_eq_left (h.2 hq), ite_eq_left hq]
  · rw [ite_eq_right (fun hp => hq (h.1 hp)), ite_eq_right hq]

private theorem ite_or_add {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) :
    (if P ∨ Q then (1 : ℕ) else 0) = (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hP : P
  · have hQ : ¬ Q := fun hQ => h ⟨hP, hQ⟩
    rw [ite_eq_left (Or.inl hP), ite_eq_left hP, ite_eq_right hQ]
  · by_cases hQ : Q
    · rw [ite_eq_left (Or.inr hQ), ite_eq_right hP, ite_eq_left hQ]
    · rw [ite_eq_right (not_or.mpr ⟨hP, hQ⟩), ite_eq_right hP, ite_eq_right hQ]

/-- Develop a base triangle from a prescribed set of old-point starts. -/
def restrictedDevelopment (base starts : Finset V) : Blocks V :=
  starts.val.map (fun z => translate z base)

theorem isTripleSystem_restrictedDevelopment (base starts : Finset V) (hbase : base.card = 3) :
    IsTripleSystem (restrictedDevelopment base starts) := by
  apply isTripleSystem_iff_mem.mpr
  intro b hb
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hb
  rw [card_translate, hbase]

/-- A pair determines the start from the position of its first endpoint
in the base triangle. -/
theorem pairMultiplicity_restrictedDevelopment (base starts : Finset V) (x y : V) :
    pairMultiplicity (restrictedDevelopment base starts) x y =
      ∑ u ∈ base, (if x - u ∈ starts ∧ y - (x - u) ∈ base then 1 else 0) := by
  rw [← Finset.card_filter]
  have hcount : pairMultiplicity (restrictedDevelopment base starts) x y =
      (starts.filter (fun z => x - z ∈ base ∧ y - z ∈ base)).card := by
    unfold pairMultiplicity restrictedDevelopment
    rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
    congr 1
    ext z
    simp [mem_translate]
  rw [hcount]
  apply Finset.card_nbij' (fun z => x - z) (fun u => x - u)
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, sub_sub_cancel] at hz ⊢
    exact ⟨hz.2.1, hz.1, hz.2.2⟩
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, sub_sub_cancel] at hu ⊢
    exact ⟨hu.2.1, hu.1, hu.2.2⟩
  · intro z _
    exact sub_sub_cancel x z
  · intro u _
    exact sub_sub_cancel x u

/-- Route selected starts of a cyclic difference class through one new point. -/
def restrictedCopy (u : W) (d : V) (starts : Finset V) : Blocks (V ⊕ W) :=
  starts.val.map (copyBlock u d)

theorem isTripleSystem_restrictedCopy (u : W) {d : V} (hd : d ≠ 0) (starts : Finset V) :
    IsTripleSystem (restrictedCopy u d starts) := by
  apply isTripleSystem_iff_mem.mpr
  intro b hb
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hb
  exact card_copyBlock u hd z

private theorem pairMultiplicity_restrictedCopy_sum (u : W) (d : V) (starts : Finset V)
    (p q : V ⊕ W) :
    pairMultiplicity (restrictedCopy u d starts) p q =
      ∑ z ∈ starts, (if p ∈ copyBlock u d z ∧ q ∈ copyBlock u d z then 1 else 0) := by
  unfold pairMultiplicity restrictedCopy
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val,
    Finset.card_filter]
  rfl

theorem pairMultiplicity_restrictedCopy_old (u : W) (d : V) (starts : Finset V)
    {x y : V} (hxy : x ≠ y) :
    pairMultiplicity (restrictedCopy u d starts) (.inl x) (.inl y) =
      (if x ∈ starts ∧ y = x + d then 1 else 0) +
      (if y ∈ starts ∧ x = y + d then 1 else 0) := by
  rw [pairMultiplicity_restrictedCopy_sum]
  have hiff (z : V) : (Sum.inl x ∈ copyBlock u d z ∧ Sum.inl y ∈ copyBlock u d z) ↔
      (x = z ∧ y = x + d) ∨ (y = z ∧ x = y + d) := by
    simp only [copyBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, or_false]
    constructor
    · rintro ⟨hx | hx, hy | hy⟩
      · exact (hxy (hx.trans hy.symm)).elim
      · exact Or.inl ⟨hx, hx.symm ▸ hy⟩
      · exact Or.inr ⟨hy, hy.symm ▸ hx⟩
      · exact (hxy (hx.trans hy.symm)).elim
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨Or.inl rfl, Or.inr h⟩
      · exact ⟨Or.inr h, Or.inl rfl⟩
  rw [Finset.sum_congr rfl fun z _ => ite_iff (hiff z),
    Finset.sum_congr rfl fun z _ => ite_or_add
      (P := x = z ∧ y = x + d) (Q := y = z ∧ x = y + d)
      (fun h => hxy (h.1.1.trans h.2.1.symm))]
  simp only [Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq]

theorem pairMultiplicity_restrictedCopy_mixed (u : W) {d : V} (hd : d ≠ 0)
    (starts : Finset V) (x : V) (v : W) :
    pairMultiplicity (restrictedCopy u d starts) (.inl x) (.inr v) =
      if v = u then (if x ∈ starts then 1 else 0) + (if x - d ∈ starts then 1 else 0)
      else 0 := by
  rw [pairMultiplicity_restrictedCopy_sum]
  simp only [copyBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, or_false, false_or]
  have he (z : V) : x = z + d ↔ x - d = z := sub_eq_iff_eq_add.symm
  by_cases hv : v = u
  · simp only [hv, and_true, he, ite_true]
    rw [Finset.sum_congr rfl fun z _ => ite_or_add
      (P := x = z) (Q := x - d = z)
      (fun h => hd (by calc d = x - (x - d) := by abel
                           _ = 0 := by rw [← h.1.trans h.2.symm, sub_self]))]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
  · simp [hv]

theorem pairMultiplicity_restrictedCopy_new (u : W) (d : V) (starts : Finset V)
    {x y : W} (hxy : x ≠ y) :
    pairMultiplicity (restrictedCopy u d starts) (.inr x) (.inr y) = 0 := by
  rw [pairMultiplicity_restrictedCopy_sum]
  refine Finset.sum_eq_zero fun z _ => ite_eq_right ?_
  simp only [copyBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
    reduceCtorEq, false_or]
  exact fun h => hxy (h.1.trans h.2.symm)

end

end SarvateZhang
