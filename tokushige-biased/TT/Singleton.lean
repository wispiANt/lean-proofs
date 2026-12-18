module

public import TT.Scalar

@[expose] public section

/-! Singleton estimates. The row selection and empty-section argument adapt
the companion two-point proof, the two-point module Singleton. -/
namespace TT
open Finset Cells
noncomputable section
variable {n : ℕ} {F : Fin 3 → Family n}

theorem mass_le_one (F : Family n) : mass Q F ≤ 1 := by
  have he : F ⊆ star ∅ := by intro X _; simp [star]
  simpa [mass_star] using mass_mono Q_pos Q_lt_one he

theorem normalized_total {b : ℝ} (x : Vector3) (h : ∀ i, 0 ≤ x i) :
    total b x = (∑ i, (x i)^b)/(P^3)^b := by
  unfold total normPow
  rw [div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => by rw [← div_eq_mul_inv, Real.div_rpow (h i) (pow_nonneg P_pos.le 3)]

theorem partner_pair (hc : UnionBound (n-3) F) (hne : ∀ i, (F i).Nonempty)
    {i j : Fin 3} (h : i ≠ j) : PairBound (F i) (F j) := by
  intro X hx Y hy
  choose Z hz using hne
  let W := fun l => if l=i then X else if l=j then Y else Z l
  have hw : ∀ l, W l ∈ F l := by
    intro l
    unfold W
    split
    · subst l; exact hx
    split
    · subst l; exact hy
    exact hz l
  apply le_trans _ (hc W hw)
  apply card_le_card
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [W] using ha⟩
  exact mem_biUnion.mpr ⟨j,mem_univ _,by simpa [W,h.symm] using ha⟩

theorem subcube_bound {E : Family n} {C : PointSet n} (h : ∀ X ∈ E, X ⊆ C) :
    mass Q E ≤ P^(n-C.card) := by
  have he : dual E ⊆ star Cᶜ := by
    intro X hx
    exact mem_filter.mpr ⟨mem_univ _,by simpa using compl_le_compl (h _ (mem_dual.mp hx))⟩
  have ht := mass_mono P_pos P_lt_one he
  rw [mass_star,card_compl,Fintype.card_fin] at ht
  have hx := mass_dual P (dual E)
  rw [dual_dual] at hx
  exact hx.le.trans ht

theorem forced {E G : Family 7} (h : PairBound E G) {X : PointSet 7}
    (hx : X ∈ E) (hc : X.card = 4) : mass Q G ≤ P^3 := by
  apply le_trans (subcube_bound (C := X) ?_) (by rw [hc])
  intro Y hy
  have he : X = X ∪ Y := eq_of_subset_of_card_le subset_union_left
    (by rw [hc]; exact h _ hx _ hy)
  exact he.symm ▸ (subset_union_right (s₁ := X) (s₂ := Y))

theorem pair_scalar {E G : Family n} (hn : 7 ≤ n) (h : PairBound E G)
    (hf : ∅ ∈ E) (hg : ∅ ∈ G) :
    (P^n)^e n + (mass Q E ^ e n + mass Q G ^ e n) < 3*(P^3)^e n := by
  have x := mass_nonneg Q_pos.le Q_lt_one.le E
  have y := mass_nonneg Q_pos.le Q_lt_one.le G
  have he (X) (hx : X ∈ E) : X.card < n-2 := by
    have := h X hx _ hg
    rw [union_empty] at this; omega
  have hg' (X) (hx : X ∈ G) : X.card < n-2 := by
    have := h _ hf X hx
    rw [empty_union] at this; omega
  have totalBound {L} (ht : table n (n-2) L) :=
    pair_cutoff (by omega) (by omega) h hf hg he hg' (use_table ht (by omega))
  rcases hn.eq_or_lt with rfl|hn
  · have hb : mass Q E + mass Q G ≤ 7/8 := (totalBound seven).trans (by norm_num)
    by_cases hx : ∀ X ∈ E, X.card < 4
    · by_cases hy : ∀ X ∈ G, X.card < 4
      · have ht := pair_cutoff (by decide) (by decide) h hf hg hx hy
          (use_table sevenSmall (by decide))
        exact scalar (by decide : 0 < 4) 7 le_rfl x y ht
          (3606/10000) (7792/10000) (6458/10000) (by norm_num [lo,hi,deg])
      push Not at hy
      obtain ⟨X,hX,hr⟩ := hy
      have hs : PairBound G E := fun A ha B hb => by rw [union_comm]; exact h B hb A ha
      exact seven_cap x y hb (forced hs hX (by have := hg' _ hX; omega))
    push Not at hx
    obtain ⟨X,hX,hr⟩ := hx
    rw [add_comm (mass Q E ^ e 7)]
    exact seven_cap y x (by linarith) (forced h hX (by have := he _ hX; omega))
  have hn' : e n = 1/(5:ℝ) := by unfold e deg; split_ifs <;> first | omega | norm_num
  rw [hn']
  rcases (show 8 ≤ n by omega).eq_or_lt with rfl|hn
  · exact scalar (by decide : 0 < 5) 8 le_rfl x y (totalBound eight)
      (3935/10000) (8579/10000) (7048/10000) (by norm_num [lo,hi,deg])
  by_cases h18 : n ≤ 18
  · exact scalar (by decide : 0 < 5) 9 hn x y (totalBound (higher hn h18))
      (3502/10000) (8749/10000) (7048/10000) (by norm_num [lo,hi,deg])
  exact scalar (by decide : 0 < 5) 19 (by omega) x y
    (show mass Q E+mass Q G ≤ 2 by linarith [mass_le_one E,mass_le_one G])
    (1092/10000) 1 (7048/10000) (by norm_num [lo,hi,deg])

theorem singleton_sum {F : Fin 3 → Family (n+1)} (hn : 6 ≤ n)
    (hc : UnionBound (n+1-3) F) (hne : ∀ i, (F i).Nonempty) (hd : ∀ i, Downward (F i)) (hr : ∀ i, Right (F i))
    {j : Fin 3} (hj : ¬(present (F j)).Nonempty) :
    total (e (n+1)) (fun i => mass Q (F i)) < 3 := by
  have hf : F j = {∅} := by
    have aux (X) (hx : X ∈ F j) : X = ∅ := by
      have hl : ∀ Y ∈ F j, Fin.last n ∉ Y := by
        intro Y hy h
        obtain ⟨Z,rfl|rfl⟩ := split_set Y
        · exact last_out _ h
        exact hj ⟨Z,mem_present.mpr hy⟩
      apply eq_empty_of_forall_notMem
      intro i hi
      have ht := lt_of_le_of_ne (Fin.le_last i) (by rintro rfl; exact hl _ hx hi)
      exact hl _ (hr j _ hx _ hi _ ht (hl _ hx)) (mem_insert_self _ _)
    obtain ⟨X,hx⟩ := hne j
    ext Y
    rw [mem_singleton]
    exact ⟨aux Y,fun h => by rw [h,← aux X hx]; exact hx⟩
  have hem (i) : ∅ ∈ F i := by
    obtain ⟨X,hX⟩ := hne i
    exact hd i X hX _ (empty_subset _)
  have haux (i k : Fin 3) (hik : i ≠ k) :
      mass Q (F j)^e (n+1) + (mass Q (F i)^e (n+1)+mass Q (F k)^e (n+1)) <
      3*(P^3)^e (n+1) := by
    rw [hf,show mass Q ({∅} : Family (n+1)) = P^(n+1) by simp [mass,Q_add]]
    exact pair_scalar (by omega) (partner_pair hc hne hik) (hem i) (hem k)
  have hp := P_pos
  rw [normalized_total _ (fun _ => mass_nonneg Q_pos.le Q_lt_one.le _),
    div_lt_iff₀ (by positivity),Fin.sum_univ_three]
  fin_cases j
  · simpa [add_assoc] using haux 1 2 (by decide)
  · have ht := haux 0 2 (by decide)
    change mass Q (F 1)^e (n+1) + _ < _ at ht
    linarith only [ht]
  · simpa [add_assoc,add_comm,add_left_comm] using haux 0 1 (by decide)

end
end TT
