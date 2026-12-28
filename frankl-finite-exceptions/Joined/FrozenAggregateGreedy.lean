module

public import Joined.FrozenAggregateTrialLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- The conditional test on an actual aggregate for a fixed pair of
private choices, using the feasible split interval. -/
noncomputable def fixedAggregatePass {a : Parameters} (b : Split a)
    (M : ℕ) (L z : ℤ) (A : Row a.n) (P Q : ℤ → Row a.n → Prop) : ℝ :=
  𝔼 o : AggregateOrders (initialSegment a.n b.m) A,
    let lo := max (-(M : ℤ)) (z-L)
    let hi := min L (z - (-(M : ℤ)))
    let i := clippedCutoff (lo-1) hi (fun i => P i (aggregatePrefix b A o i))
    if lo ≤ i ∧ (z-i ≤ -(M : ℤ) ∨ Q (z-i) (aggregateRemainder b A o i (z-i)))
      then (1 : ℝ) else 0

open Classical in
/-- Conditional on the two private choices, the mean of the actual
aggregate field equals the greedy survival at the same rank. -/
theorem aggregate_greedy_marginal {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {M : ℕ} {L : ℤ} (P Q : ℤ → Row a.n → Prop) (z : ℤ)
    (hz₁ : -2*(M : ℤ) ≤ z) (hz₂ : z ≤ 2*L)
    (hK : M ≤ b.K) (hg : L ≤ (b.g : ℤ))
    (hk : (2*(b.K : ℤ)+z).toNat ≤ b.m) (hl : (2*(b.g : ℤ)-z).toNat ≤ b.N)
    (hsize : (2*(b.K : ℤ)+z).toNat+(2*(b.g : ℤ)-z).toNat = a.d+a.d)
    (hBottomP : ∀ U, P (-(M : ℤ)) U)
    (hBottomQ : ∀ V, Q (-(M : ℤ)) V)
    (hNestP : ∀ π : ChainOrders b,
      ∀ i j, -(M : ℤ) ≤ i → i ≤ j → j ≤ L →
        P j (orderedSegment (rankPairInside b hm) π.1 0 ((b.K : ℤ)+j).toNat ∪
          orderedSegment (rankPairOutside b hm) π.2 0 ((b.g : ℤ)-j).toNat) →
        P i (orderedSegment (rankPairInside b hm) π.1 0 ((b.K : ℤ)+i).toNat ∪
          orderedSegment (rankPairOutside b hm) π.2 0 ((b.g : ℤ)-i).toNat))
    (hNestQ : ∀ π : ChainOrders b,
      ∀ s ∈ Icc (-(M : ℤ)) L, ∀ i j, -(M : ℤ) ≤ i → i ≤ j → j ≤ L →
        Q j (orderedSegment (rankPairInside b hm) π.1 ((b.K : ℤ)+s).toNat ((b.K : ℤ)+j).toNat ∪
          orderedSegment (rankPairOutside b hm) π.2 ((b.g : ℤ)-s).toNat ((b.g : ℤ)-j).toNat) →
        Q i (orderedSegment (rankPairInside b hm) π.1 ((b.K : ℤ)+s).toNat ((b.K : ℤ)+i).toNat ∪
          orderedSegment (rankPairOutside b hm) π.2 ((b.g : ℤ)-s).toNat ((b.g : ℤ)-i).toNat)) :
    (𝔼 A ∈ aggregateRank b z, fixedAggregatePass b M L z A P Q) =
    (𝔼 π : ChainOrders b,
      if z ≤ greedyOrderCutoffSum
        (π.1.toEmbedding.trans (rankPairInside b hm))
        (π.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g M L P Q
      then (1 : ℝ) else 0) := by
  classical
  let k := (2*(b.K : ℤ)+z).toNat
  let l := (2*(b.g : ℤ)-z).toNat
  have hoff : (k : ℤ) = 2*(b.K : ℤ)+z := by
    rw [Int.toNat_of_nonneg]
    omega
  rw [frozen_aggregate_rank_expectation b hm k l z hsize hoff]
  have H := frozen_pair_marginal_on_ordered_parts (M := M)
    (rankPairInside b hm) (rankPairOutside b hm) P Q z hz₁ hz₂ hK hg hk hl
    hBottomP hBottomQ hNestP hNestQ
  rw [H]
  apply expect_congr rfl
  intro U hU
  apply expect_congr rfl
  intro V hV
  have hU' := (mem_powersetCard.mp hU).2
  have hV' := (mem_powersetCard.mp hV).2
  rw [dif_pos ⟨hU',hV'⟩]
  exact frozen_aggregate_order_test b hm U V hU' hV' P Q z

/-- The field H_z is the independent private average of the
fixed-choice tests of the same aggregate. -/
theorem aggregate_trial_private_average {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (z : ℤ) (A : Row a.n) :
    aggregateTrialPass f z A = ∑ u, ∑ v, f.weight u*f.weight v *
      fixedAggregatePass b M L z A
        (fun j X => j = -(M : ℤ) ∨ f.test u j X = true)
        (fun j X => f.test v j X = true) := by
  classical
  unfold aggregateTrialPass fixedAggregatePass
  rw [show ∀ (F : AggregateOrders (initialSegment a.n b.m) A → ℝ),
    expectation univ F = (𝔼 o, F o) from fun F => (expect_eq_sum_div_card _ _).symm]
  simp_rw [mul_expect,expect_sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply expect_congr rfl
  intro o _
  congr 1
  have hh : z + (M : ℤ) = z - (-(M : ℤ)) := by omega
  simp only [hh]
  split_ifs <;> simp_all [not_lt] <;> omega

end WindowRanks
