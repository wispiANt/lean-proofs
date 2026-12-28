module

public import Joined.Tree.CompletedBlockLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

variable {m N n : ℕ}

/-- Summing a statistic of the shared orders and the two private
coins gives the product mixture of the four uniform-order laws. -/
theorem pairedCapWeight_expect (θ η : ℝ) (F : GreedyOrderPair m N → ℝ) :
    (∑ x, pairedCapWeight θ η x*F x) =
      ∑ c : Bool, ∑ d : Bool, capCoinWeight θ c*capCoinWeight η d*(𝔼 π, F ((c,d),π)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only [pairedCapWeight, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, ← mul_div_assoc]
  rw [← sum_div,← mul_sum]

/-- The concrete greedy cutoff uses the first capped block at the
origin and the second capped block at the realized remaining start. -/
theorem completed_greedy_capped_blocks (A : CompletedOrderData m N n) (a b : ℕ)
    (cap₁ cap₂ : AdjacentRankCap) (x : GreedyOrderPair m N) :
    let X := A.cappedBlock a cap₁ x.1.1 x.2 0 0
    let s := (((a*A.K : ℕ) : ℤ)+X).toNat
    let u := (((a*A.g : ℕ) : ℤ)-X).toNat
    A.greedy a b cap₁ cap₂ x = X+A.cappedBlock b cap₂ x.1.2 x.2 s u := by
  simp only [CompletedOrderData.greedy,CompletedOrderData.cappedBlock,greedyRankCutoffs,chainBlock_zero]

/-- Fixed-origin capped statistics can be expressed with the existing
integer encoding, including at the artificial bottom of the clip. -/
theorem completed_capped_block_origin (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) (coin : Bool) (π : OrderPair m N) :
    A.cappedBlock b cap coin π 0 0 =
      ((min (A.encodedCutoff b π) (cap.cutoff+1+(if coin then 1 else 0)) : ℕ) : ℤ)
        +A.lo b-1 := by
  have hlo : A.lo b ≤ A.hi b := by
    change -(b : ℤ)*A.M ≤ (b : ℤ)*A.L
    exact (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega) :
      -(b : ℤ)*(A.M : ℤ) ≤ 0).trans (by positivity)
  have hc : A.lo b ≤ A.cutoff b π := (lastPassing_bounds hlo _).1
  let T := A.lo b+(cap.cutoff : ℤ)+(if coin then 1 else 0)
  have hT : A.lo b ≤ T := by dsimp [T]; cases coin <;> simp <;> omega
  have hm := le_min hc hT
  have he := signed_cap_rank (A.lo b) (A.cutoff b π) hc cap.cutoff coin
  change encodeCutoff (A.lo b) (min (A.cutoff b π) T) = _ at he
  have he' := congrArg (fun k : ℕ => (k : ℤ)) he
  have hl : ((encodeCutoff (A.lo b) (min (A.cutoff b π) T) : ℕ) : ℤ) =
      min (A.cutoff b π) T-A.lo b+1 := by
    rw [encodeCutoff,Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg (sub_nonneg.mpr hm)]
  rw [hl] at he'
  simp only [CompletedOrderData.cappedBlock,chainBlock_zero]
  change min (A.cutoff b π) T =
    ((min (encodeCutoff (A.lo b) (A.cutoff b π)) (cap.cutoff+1+(if coin then 1 else 0)) : ℕ) : ℤ)
      +A.lo b-1
  have hcoin : (if coin then cap.cutoff+2 else cap.cutoff+1) =
      cap.cutoff+1+(if coin then 1 else 0) := by cases coin <;> simp [Nat.add_assoc]
  rw [hcoin] at he'
  linarith only [he']

end WindowTree
