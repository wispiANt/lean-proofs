module

public import Joined.Long.StopRecovery

@[expose] public section

/-! The second row of a trial as a chain row. Reversing both orders inside an aggregate of
offset `z` turns the complement of the first row at `i` into the row at `z - i` of the
reversed chain. So the trial succeeds if and only if the two cutoffs add up to at least `z`. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

/-- Reversal of the first `k` positions. -/
def headRev (n k : ℕ) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm
    (fun j => if h : (j:ℕ) < k ∧ k ≤ n then ⟨k - 1 - j, by omega⟩ else j) fun j => by
      by_cases h : (j:ℕ) < k ∧ k ≤ n
      · have h2 : k - 1 - (j:ℕ) < k ∧ k ≤ n := by omega
        apply Fin.ext
        simp only [h, and_self, dite_true, h2]
        omega
      · simp only [h, dite_false]

theorem head_rev_val {n k : ℕ} (hk : k ≤ n) (j : Fin n) :
    ((headRev n k j : Fin n) : ℕ) = if (j:ℕ) < k then k - 1 - j else j := by
  change (((if h : (j:ℕ) < k ∧ k ≤ n then ⟨k - 1 - j, by omega⟩ else j : Fin n)) : ℕ) = _
  split_ifs <;> first | rfl | omega

theorem head_rev_prefix {n k p : ℕ} (hk : k ≤ n) (hp : p ≤ k) (e : Equiv.Perm (Fin n)) :
    orderedPrefix ((headRev n k).trans e) (k - p) = orderedPrefix e k \ orderedPrefix e p := by
  ext x
  have h : ((headRev n k).trans e).symm x = headRev n k (e.symm x) := rfl
  rw [orderedPrefix_mem, mem_sdiff, orderedPrefix_mem, orderedPrefix_mem, h, head_rev_val hk]
  split_ifs <;> omega

variable {a : Parameters} (b : Split a)

/-- Both orders reversed inside the aggregate of offset `z`. -/
def secondOrder (z : ℤ) (o : ChainOrders b) : ChainOrders b :=
  ((headRev b.m (2 * (b.K : ℤ) + z).toNat).trans o.1,
    (headRev b.N (2 * (b.g : ℤ) - z).toNat).trans o.2)

theorem second_order_row (hm : b.m ≤ a.n) (o : ChainOrders b) {i z : ℤ}
    (h1 : 0 ≤ (b.K : ℤ) + i) (h2 : 0 ≤ (b.K : ℤ) + (z - i)) (h3 : 0 ≤ (b.g : ℤ) - i)
    (h4 : 0 ≤ (b.g : ℤ) - (z - i)) (h5 : 2 * (b.K : ℤ) + z ≤ b.m) (h6 : 2 * (b.g : ℤ) - z ≤ b.N) :
    aggregateRow b hm o z \ (chainOfOrders o).row i =
      (chainOfOrders (secondOrder b z o)).row (z - i) := by
  classical
  have e1 : ((b.K : ℤ) + (z - i)).toNat = (2 * (b.K : ℤ) + z).toNat - ((b.K : ℤ) + i).toNat := by omega
  have e2 : ((b.g : ℤ) - (z - i)).toNat = (2 * (b.g : ℤ) - z).toNat - ((b.g : ℤ) - i).toNat := by omega
  rw [chain_row_as_rank_pair hm, chain_row_as_rank_pair hm, e1, e2, secondOrder,
    head_rev_prefix (by omega) (by omega), head_rev_prefix (by omega) (by omega)]
  set X : RowPair b.m b.N := (orderedPrefix o.1 ((b.K : ℤ) + i).toNat,
    orderedPrefix o.2 ((b.g : ℤ) - i).toNat) with hX
  set Y : RowPair b.m b.N := (orderedPrefix o.1 (2 * (b.K : ℤ) + z).toNat \ X.1,
    orderedPrefix o.2 (2 * (b.g : ℤ) - z).toNat \ X.2) with hY
  have hsub1 : X.1 ⊆ orderedPrefix o.1 (2 * (b.K : ℤ) + z).toNat := fun x hx => by
    rw [hX] at hx; rw [orderedPrefix_mem] at hx ⊢; omega
  have hsub2 : X.2 ⊆ orderedPrefix o.2 (2 * (b.g : ℤ) - z).toNat := fun x hx => by
    rw [hX] at hx; rw [orderedPrefix_mem] at hx ⊢; omega
  have hagg : aggregateRow b hm o z = rankPairRow b hm X ∪ rankPairRow b hm Y := by
    rw [← rank_pair_union b hm X Y, hY]
    dsimp only
    rw [union_sdiff_of_subset hsub1, union_sdiff_of_subset hsub2, aggregateRow]
  have hdis : Disjoint (rankPairRow b hm X) (rankPairRow b hm Y) :=
    (rankPairRow_disjoint_iff b hm X Y).mpr ⟨disjoint_sdiff, disjoint_sdiff⟩
  rw [hagg, union_sdiff_cancel_left hdis]

/-- The reversal preserves the uniform law of the orders. -/
theorem expect_second_order (z : ℤ) (F : ChainOrders b → ℝ) :
    𝔼 o : ChainOrders b, F (secondOrder b z o) = 𝔼 o : ChainOrders b, F o := by
  let E : ChainOrders b ≃ ChainOrders b :=
    (Equiv.mulRight (headRev b.m (2 * (b.K : ℤ) + z).toNat)).prodCongr
      (Equiv.mulRight (headRev b.N (2 * (b.g : ℤ) - z).toNat))
  exact Fintype.expect_equiv E _ _ fun _ => rfl

theorem trial_success_iff {M M' : ℕ} {L L' : ℤ} (hm : b.m ≤ a.n) (f : PrivateRankTests b M L)
    (f' : PrivateRankTests b M' L') (hf' : f'.Valid) (hL' : -(M' : ℤ) ≤ L') (u : Fin f.count)
    (u' : Fin f'.count) (o : ChainOrders b) {z : ℤ} (hlow : -(M' : ℤ) ≤ z - f.cutoff o u)
    (h1 : 0 ≤ (b.K : ℤ) + f.cutoff o u) (h2 : 0 ≤ (b.K : ℤ) + (z - f.cutoff o u))
    (h3 : 0 ≤ (b.g : ℤ) - f.cutoff o u) (h4 : 0 ≤ (b.g : ℤ) - (z - f.cutoff o u))
    (h5 : 2 * (b.K : ℤ) + z ≤ b.m) (h6 : 2 * (b.g : ℤ) - z ≤ b.N) :
    f'.test u' (z - f.cutoff o u) (aggregateRow b hm o z \ (chainOfOrders o).row (f.cutoff o u)) = true
      ↔ z ≤ f.cutoff o u + f'.cutoff (secondOrder b z o) u' := by
  rw [second_order_row b hm o h1 h2 h3 h4 h5 h6]
  rcases hlow.eq_or_lt with h | h
  · have h7 := (hf'.2.2 u').2.2.2.2.2.2.2.2.2.1
      ((chainOfOrders (secondOrder b z o)).row (z - f.cutoff o u))
    have h8 := (clippedCutoff_bounds (-(M' : ℤ)) L' hL' fun j =>
      f'.test u' j ((chainOfOrders (secondOrder b z o)).row j) = true).1
    change -(M' : ℤ) ≤ f'.cutoff (secondOrder b z o) u' at h8
    rw [← h] at h7 ⊢
    refine ⟨fun _ => by omega, fun _ => ?_⟩
    by_contra h9
    simp [h9] at h7
  · rw [← clipped_chain_survival f' hf' (secondOrder b z o) u' _ h]
    omega

end WindowLong
