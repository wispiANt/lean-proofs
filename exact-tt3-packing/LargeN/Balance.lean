module

public import LargeN.Defs

@[expose] public section

/-! # Making a nearly balanced partition balanced -/

open Finset
open scoped Classical

namespace LargeN

variable {V : Type} {adj : V → V → Prop}

/-- Changing the class of the vertices of `X` creates at most `2 |X| |S|` defects. -/
lemma defects_change (S X : Finset V) (c c' : V → Fin 3) (h : ∀ v ∈ S, v ∉ X → c' v = c v) :
    #(defects adj S c') ≤ #(defects adj S c) + 2 * #X * #S := by
  have : defects adj S c' ⊆ defects adj S c ∪ (X ×ˢ S ∪ S ×ˢ X) := by
    intro p hp
    simp only [defects, mem_filter, mem_product, mem_union] at hp ⊢
    by_cases h1 : p.1 ∈ X
    · exact Or.inr (Or.inl ⟨h1, hp.1.2⟩)
    by_cases h2 : p.2 ∈ X
    · exact Or.inr (Or.inr ⟨hp.1.1, h2⟩)
    · rw [← h _ hp.1.1 h1, ← h _ hp.1.2 h2]; exact Or.inl hp
  refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
  have := card_union_le (X ×ˢ S) (S ×ˢ X)
  rw [card_product, card_product] at this
  nlinarith

lemma sum_classes (S : Finset V) (c : V → Fin 3) : ∑ i, #{v ∈ S | c v = i} = #S :=
  (card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)).symm

/-- Moving one vertex `v` from class `i` to class `j`. -/
lemma balance_move (S : Finset V) (c : V → Fin 3) {v : V} {i j : Fin 3} (hv : v ∈ S)
    (hi : c v = i) (hij : i ≠ j) (k : Fin 3) :
    #{u ∈ S | Function.update c v j u = k} + (if k = i then 1 else 0) =
      #{u ∈ S | c u = k} + if k = j then 1 else 0 := by
  have e : ∀ f : V → Fin 3, #{u ∈ S | f u = k} =
      #{u ∈ S.erase v | f u = k} + if f v = k then 1 else 0 := by
    intro f
    conv_lhs => rw [← insert_erase hv]
    rw [filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl
  have e2 : #{u ∈ S.erase v | Function.update c v j u = k} = #{u ∈ S.erase v | c u = k} := by
    congr 1; refine filter_congr fun u hu => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hu)]
  rw [e, e c, e2, Function.update_self, hi]
  simp only [eq_comm (a := k)]
  split_ifs <;> omega

/-- The induction for `exists_balanced`. -/
lemma balance_aux (S : Finset V) (m : ℕ) : ∀ c : V → Fin 3,
    ∑ i, (#{v ∈ S | c v = i} - #S / 3) ≤ m →
    ∃ c' : V → Fin 3, Balanced S c' ∧ #{v ∈ S | c' v ≠ c v} ≤ m + 1 := by
  induction m with
  | zero =>
    intro c hc
    refine ⟨c, ?_, by simp⟩
    have h1 := sum_classes S c
    rw [Fin.sum_univ_three] at hc h1
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  | succ m ih =>
    intro c hc
    by_cases hb : Balanced S c
    · exact ⟨c, hb, by simp⟩
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => #{v ∈ S | c v = i}) univ_nonempty
    obtain ⟨j, -, hj⟩ := exists_min_image univ (fun i => #{v ∈ S | c v = i}) univ_nonempty
    have hd : #{v ∈ S | c v = j} + 2 ≤ #{v ∈ S | c v = i} := by
      by_contra h
      exact hb fun a b => by have := hi a (mem_univ _); have := hj b (mem_univ _); omega
    have hij : i ≠ j := by rintro rfl; omega
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #{v ∈ S | c v = i} by omega)
    obtain ⟨hvS, hvi⟩ := mem_filter.1 hv
    have hm := balance_move S c hvS hvi hij
    set c1 := Function.update c v j with hc1
    have h1 := sum_classes S c
    have hch : ∀ c' : V → Fin 3, #{u ∈ S | c' u ≠ c u} ≤ #{u ∈ S | c' u ≠ c1 u} + 1 := by
      intro c'
      refine (card_le_card (t := insert v {u ∈ S | c' u ≠ c1 u}) ?_).trans (card_insert_le _ _)
      intro u hu
      by_cases huv : u = v
      · simp [huv]
      · rw [mem_insert, mem_filter, hc1, Function.update_of_ne huv]
        exact Or.inr (mem_filter.1 hu)
    have hi' := fun k => hi k (mem_univ _)
    have hj' := fun k => hj k (mem_univ _)
    clear hi hj
    rw [Fin.sum_univ_three] at hc h1
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, and_true] at hm hi' hj'
    by_cases hq : #{v ∈ S | c v = j} < #S / 3
    · obtain ⟨c', h2, h3⟩ := ih c1 (by
        rw [Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp at hm hi' hj' hd hq hij <;> omega)
      exact ⟨c', h2, (hch c').trans (by omega)⟩
    · refine ⟨c1, ?_, (hch c1).trans (by simp)⟩
      have : ∀ k, #S / 3 ≤ #{u ∈ S | c1 u = k} ∧ #{u ∈ S | c1 u = k} ≤ #S / 3 + 1 := by
        simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two, and_true]
        fin_cases i <;> fin_cases j <;> simp at hm hi' hj' hd hq hij <;> omega
      intro a b
      have h4 := this a; have h5 := this b; omega

/-- If all classes have at most `|S|/3 + d` elements, a balanced partition is obtained by changing
the class of at most `3 d + 3` vertices. -/
theorem exists_balanced (S : Finset V) (c : V → Fin 3) (d : ℕ)
    (h : ∀ i, 3 * #{v ∈ S | c v = i} ≤ #S + 3 * d) :
    ∃ c' : V → Fin 3, Balanced S c' ∧ #{v ∈ S | c' v ≠ c v} ≤ 3 * d + 3 := by
  have h1 := sum_classes S c
  have h2 : ∑ i, (#{v ∈ S | c v = i} - #S / 3) ≤ 3 * d + 2 := by
    have a := h 0; have b := h 1; have e := h 2
    rw [Fin.sum_univ_three] at h1 ⊢
    omega
  exact balance_aux S _ c h2

/-- The same with the number of defects. -/
theorem exists_balanced_defects (S : Finset V) (c : V → Fin 3) (d : ℕ)
    (h : ∀ i, 3 * #{v ∈ S | c v = i} ≤ #S + 3 * d) :
    ∃ c' : V → Fin 3, Balanced S c' ∧
      #(defects adj S c') ≤ #(defects adj S c) + 2 * (3 * d + 3) * #S := by
  obtain ⟨c', h1, h2⟩ := exists_balanced S c d h
  refine ⟨c', h1, (defects_change S {v ∈ S | c' v ≠ c v} c c' ?_).trans ?_⟩
  · intro v hv h3; by_contra h4; exact h3 (mem_filter.2 ⟨hv, h4⟩)
  · gcongr


end LargeN
