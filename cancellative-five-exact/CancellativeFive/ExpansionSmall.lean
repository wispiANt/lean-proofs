module

public import CancellativeFive.Weighted

@[expose] public section

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [DecidableEq V]

/-- Retaining just the choices of zero or one element from a new block. -/
private theorem choose_block_le (m n k : ℕ) :
    n.choose (k+1) + m * n.choose k ≤ (m + n).choose (k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_add, Nat.choose_succ_succ]
    have := Nat.choose_le_choose k (show n ≤ m + n by omega)
    rw [← Nat.add_assoc, Nat.add_comm ((m + n).choose k)]
    exact Nat.add_le_add ih this

/-- Choosing at most one item from each block gives a subset of all choices. -/
theorem esym_nat_le_choose (S : Finset V) (b : V → ℕ) (j : ℕ) :
    (∑ T ∈ S.powersetCard j, ∏ i ∈ T, b i) ≤ (∑ i ∈ S, b i).choose j := by
  induction S using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j => rw [powersetCard_eq_empty.mpr (by simp), sum_empty]; exact Nat.zero_le _
  | insert a S ha ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [sum_insert ha, powersetCard_succ_insert ha, sum_union, sum_image]
      · have hp : ∀ T ∈ S.powersetCard j,
            (∏ i ∈ insert a T, b i) = b a * ∏ i ∈ T, b i := by
          intro T hT
          exact prod_insert (fun h => ha ((mem_powersetCard.mp hT).1 h))
        rw [sum_congr rfl hp, ← mul_sum]
        exact (Nat.add_le_add (ih (j+1)) (Nat.mul_le_mul_left _ (ih j))).trans
          (choose_block_le _ _ _)
      · intro T hT U hU heq
        have ht : a ∉ T := fun h => ha ((mem_powersetCard.mp hT).1 h)
        have hu : a ∉ U := fun h => ha ((mem_powersetCard.mp hU).1 h)
        rw [← erase_insert ht, ← erase_insert hu]
        exact congrArg (·.erase a) heq
      · rw [disjoint_left]
        intro T hT ht
        obtain ⟨U, _, rfl⟩ := mem_image.mp ht
        exact ha ((mem_powersetCard.mp hT).1 (mem_insert_self _ _))

variable [Fintype V] {H : Finset (Finset V)}

/-- Integer expansion by the subsets of an edge weighted with the extra copies. -/
theorem expansion_small (hc : Canc H) (D : ℕ → ℕ)
    (hd : ∀ T : Finset V, T.card ≤ 5 → (H.filter fun E => T ⊆ E).card ≤ D T.card)
    (b : V → ℕ) :
    (∑ E ∈ H, ∏ i ∈ E, (1 + b i)) ≤ ∑ j ∈ range 6, D j * (∑ i, b i).choose j := by
  have layers : ∀ E ∈ H, (∏ i ∈ E, (1 + b i)) =
      ∑ j ∈ range 6, ∑ T ∈ (univ : Finset V).powersetCard j,
        if T ⊆ E then ∏ i ∈ T, b i else 0 := by
    intro E he
    rw [prod_one_add, ← sum_fiberwise_of_maps_to (g := card) (t := range 6)
      (fun T ht => by
        rw [mem_range]
        have := card_le_card (mem_powerset.mp ht)
        have := hc.1 E he
        omega) (fun T => ∏ i ∈ T, b i)]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext T
    simp [mem_powersetCard, and_comm]
  rw [sum_congr rfl layers, sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [sum_comm]
  refine le_trans ?_ (Nat.mul_le_mul_left (D j) (esym_nat_le_choose univ b j))
  rw [mul_sum]
  refine sum_le_sum fun T hT => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  have ht := (mem_powersetCard.mp hT).2
  have bound := hd T (by rw [ht]; exact Nat.le_of_lt_succ (mem_range.mp hj))
  rw [ht] at bound
  exact Nat.mul_le_mul_right _ bound

end CancellativeFive.Weighted
