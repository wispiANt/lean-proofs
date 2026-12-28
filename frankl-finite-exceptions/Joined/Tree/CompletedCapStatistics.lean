module

public import Joined.Tree.CompletedCapProducts

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

variable {m N n : ℕ}

/-- Each child keeps its own private cap and its uniform marginal
order in the experiment for the actual merger. -/
theorem completed_capped_statistics (A : CompletedOrderData m N n) (a b : ℕ)
    (cap₁ cap₂ : AdjacentRankCap) (f : ℤ → ℝ) :
    let W := pairedCapWeight (m := m) (N := N) cap₁.weight cap₂.weight
    (∑ x : GreedyOrderPair m N, W x*f (A.cappedBlock a cap₁ x.1.1 x.2 0 0)) =
      (1-cap₁.weight)*(𝔼 π, f (A.cappedBlock a cap₁ false π 0 0))+
         cap₁.weight*(𝔼 π, f (A.cappedBlock a cap₁ true π 0 0)) ∧
    (∑ x : GreedyOrderPair m N, W x*f (A.cappedBlock b cap₂ x.1.2 x.2 0 0)) =
      (1-cap₂.weight)*(𝔼 π, f (A.cappedBlock b cap₂ false π 0 0))+
         cap₂.weight*(𝔼 π, f (A.cappedBlock b cap₂ true π 0 0)) := by
  intro W
  dsimp only [W]
  rw [pairedCapWeight_expect cap₁.weight cap₂.weight (fun x => f (A.cappedBlock a cap₁ x.1.1 x.2 0 0)),
    pairedCapWeight_expect cap₁.weight cap₂.weight (fun x => f (A.cappedBlock b cap₂ x.1.2 x.2 0 0))]
  simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true]
  constructor <;> ring

/-- On a fixed-origin cap law the signed mean and centered power are
exactly the statistics of the encoded completed node. -/
theorem completed_capped_statistics_encoded (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) (h : ℝ) :
    let E (f : ℤ → ℝ) := (1-cap.weight)*(𝔼 π, f (A.cappedBlock b cap false π 0 0))+
      cap.weight*(𝔼 π, f (A.cappedBlock b cap true π 0 0))
    E (fun z => (z : ℝ)) = A.signedMean b cap ∧
    E (fun z => |(z : ℝ)-A.signedMean b cap|^h) = A.cappedVariance b cap h := by
  intro E
  have hfalse (π : OrderPair m N) : (A.cappedBlock b cap false π 0 0 : ℝ) =
      (min (A.encodedCutoff b π) (cap.cutoff+1) : ℕ) + (A.lo b : ℝ)-1 := by
    exact_mod_cast completed_capped_block_origin A b cap false π
  have htrue (π : OrderPair m N) : (A.cappedBlock b cap true π 0 0 : ℝ) =
      (min (A.encodedCutoff b π) (cap.cutoff+2) : ℕ) + (A.lo b : ℝ)-1 := by
    have h := completed_capped_block_origin A b cap true π
    norm_num at h
    exact_mod_cast h
  constructor
  · simp only [E,hfalse,htrue,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
      CompletedOrderData.signedMean,CompletedOrderData.encodedMean]
    ring
  · simp only [E,hfalse,htrue,CompletedOrderData.signedMean,CompletedOrderData.cappedVariance]
    have he (x : ℝ) : x+(A.lo b : ℝ)-1-(A.encodedMean b cap+(A.lo b : ℝ)-1) =
        x-A.encodedMean b cap := by ring
    simp only [he]

end WindowTree
