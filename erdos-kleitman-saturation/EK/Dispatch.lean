module
public import EK.SliceLimit
public import EK.PackingLimit
@[expose] public section

open Finset
namespace EK.SliceProof

/-- The exceptional-coordinate count is an integer. If there are fewer
than sixty candidates but more than r/10000 upper coordinates, some
candidate must have a tiny count by the excess budget. -/
theorem dispatch {V : Type} [Fintype V] [DecidableEq V] {r L : ℕ}
    {P : Blocks V r} {F : Finset (Finset V)} {S : Finset V}
    {U : Finset (Fin r)} {j : Fin r}
    (hr : 1000000000000000 + 100000*L ≤ r) (hl : Large P r) (hv : Valid P F)
    (hs : S ∉ F) (hj : j ∈ U) (hu : ∀ i ∈ U, (P.B i).card ≤ 2*count P S i)
    (hn : ¬ Regular P S L) :
    (10000 * U.card ≤ r ∧ ∃ i, i ∉ U ∧ 3*count P S i < (P.B i).card) ∨
    (∃ K : Finset (Fin r), K.card = 60 ∧ ∀ i ∈ K, i ∉ U ∧ 3*count P S i < (P.B i).card) ∨
    (5 * U.card ≤ 2*r ∧ ∃ i, i ∉ U ∧ 1000000000*count P S i ≤ (P.B i).card) ∨
    (∃ i k, i ∉ U ∧ 1000000000*count P S i ≤ (P.B i).card ∧
      ((i = k ∧ 11*r ≤ 10*(P.B i).card) ∨
        (i ≠ k ∧ k ∉ U ∧ 3*count P S k < (P.B k).card))) ∨
    (∃ i, i ∉ U ∧ 1000000000*count P S i ≤ (P.B i).card ∧
      ∃ D : Finset (Fin r), r ≤ 3*D.card ∧ ∀ k ∈ D, k ∈ U ∧ k ≠ j ∧ ¬ Good P S k) := by
  classical
  have hpos : 0 < r := by omega
  have hlow (i) (hi : 3 * count P S i < (P.B i).card) : i ∉ U := by
    intro hm
    have := hu i hm
    omega
  by_cases h₁ : 10000 * U.card ≤ r
  · obtain ⟨i,hi⟩ := hv.exists_exception hpos hl hs (hu j hj)
    exact Or.inl ⟨h₁,i,hlow i (by omega),by omega⟩
  right
  let E := univ.filter (fun i => 3 * count P S i < (P.B i).card)
  by_cases h₂ : 60 ≤ E.card
  · obtain ⟨K,hk,he⟩ := exists_subset_card_eq h₂
    exact Or.inl ⟨K,he,fun i hi => ⟨hlow i (mem_filter.mp (hk hi)).2,
      (mem_filter.mp (hk hi)).2⟩⟩
  right
  have hlarge : ∃ i ∈ E, 1000000000*count P S i ≤ (P.B i).card := by
    by_contra! h
    have hb := hv.exception_budget hpos hl hs U hu
    rw [total_budget,Nat.mul_one] at hb
    have ht (i : Fin r) : allowance P S i - 1 ≤ if i ∈ E then 1000000000 else 0 := by
      by_cases hi : i ∈ E
      · rw [if_pos hi]
        have hs' := h i hi
        have he : allowance P S i < 1000000000 := by
          rw [allowance,Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
          omega
        omega
      · rw [if_neg hi]
        have hs' : (P.B i).card ≤ 3 * count P S i := by
          by_contra! ho
          exact hi (mem_filter.mpr ⟨mem_univ _,ho⟩)
        have he : allowance P S i < 2 := by
          rw [allowance,Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
          omega
        omega
    have he := hb.trans (total_mono ht)
    rw [total_budget] at he
    omega
  obtain ⟨i,hi,ht⟩ := hlarge
  have hiU := hlow i (mem_filter.mp hi).2
  by_cases h₃ : 5 * U.card ≤ 2*r
  · exact Or.inl ⟨h₃,i,hiU,ht⟩
  right
  by_cases h₄ : 11*r ≤ 10*(P.B i).card
  · exact Or.inl ⟨i,i,hiU,ht,Or.inl ⟨rfl,h₄⟩⟩
  by_cases h₅ : ∃ k, i ≠ k ∧ 3*count P S k < (P.B k).card
  · obtain ⟨k,hik,hk⟩ := h₅
    exact Or.inl ⟨i,k,hiU,ht,Or.inr ⟨hik,hlow k hk,hk⟩⟩
  have hrest (k) (hk : k ≠ i) : (P.B k).card ≤ 3*count P S k := by
    by_contra! ho
    exact h₅ ⟨k,hk.symm,ho⟩
  have hsmall : count P S i ≤ 1 := by
    apply hv.small_slice hpos hl hs U hu _ i (by omega)
    · intro k hk
      have := hrest k hk
      omega
    · rw [total_budget,Nat.mul_one]
      omega
  let G := U.filter (fun k => Good P S k)
  have hg : G.card < 396*L+2 := by
    by_contra! h
    exact hn ⟨i,by omega,hsmall,hrest,G,fun hi => hiU (mem_filter.mp hi).1,
      fun _ hk => (mem_filter.mp hk).2,h⟩
  let D := U \ insert j G
  have hd : r ≤ 3*D.card := by
    have he := card_sdiff_add_card_inter U (insert j G)
    have hle := (card_le_card (inter_subset_right (s₁ := U) (s₂ := insert j G))).trans
      (card_insert_le j G)
    unfold D
    omega
  refine Or.inr ⟨i,hiU,ht,D,hd,?_⟩
  intro k hk
  obtain ⟨hk',hn'⟩ := mem_sdiff.mp hk
  exact ⟨hk',fun e => hn' (mem_insert.mpr (.inl e)),
    fun h => hn' (mem_insert_of_mem (mem_filter.mpr ⟨hk',h⟩))⟩

end EK.SliceProof
