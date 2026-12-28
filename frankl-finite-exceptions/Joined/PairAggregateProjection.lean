module

public import Joined.ActualCentralPairVariance

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem central_order_row_coordinates {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (o : ChainOrders b) :
    (chainOfOrders o).row 0 = rankPairRow b hm (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g) := by
  rw [chain_row_prefix hm]
  simp only [Int.add_zero,Int.sub_zero,Int.toNat_natCast,rank_pair_inside_eq,rank_pair_outside_eq,rankPairRow]

private theorem central_rows_union_coordinates {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (U U' : Row b.m) (V V' : Row b.N) :
    rankPairRow b hm (U,V) ∪ rankPairRow b hm (U',V') =
      rankPairRow b hm (U ∪ U',V ∪ V') := by
  unfold rankPairRow
  simp only [Prod.fst,Prod.snd,map_union]
  exact union_union_union_comm _ _ _ _

/-- The private cutoff projection loss in the actual pair experiment
is controlled by the pair aggregate squared error. The aggregate
extensions contribute a nonnegative sum of conditional variances. -/
theorem pair_aggregate_projection_variance {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hk : 0 < b.K) (hl : 0 < b.g) (hI : 9*b.K ≤ b.m) (hO : 9*b.g ≤ b.N)
    (μ : ℝ) (c : Fin a.n → ℝ) (hP : f.Projected μ c) :
    f.average (fun o u => ((f.cutoff o u : ℝ)-μ-score c ((chainOfOrders o).row 0))^2) ≤
      2*pairAggregateError f := by
  classical
  let R := Ioc (-((M + M : ℕ) : ℤ)) (max 0 (L+L))
  let term (z : ℤ) (A : Row a.n) :=
    aggregateTrialPass f z A-(if z ≤ 0 then 1 else 0)
  let mean (S : Row a.n) (z : ℤ) := expectation (aggregateExtensions b S z) (term z)
  let B (S : Row a.n) := ∑ z ∈ R, mean S z
  let C (U : Row b.m) (V : Row b.N) :=
    B (rankPairRow b hm (U,V))-2*μ-score c (rankPairRow b hm (U,V))
  have H := actual_central_residual_pair_variance f hf hm hk hl hI hO μ c hP C
  dsimp only at H
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [pairAggregateError,Window.expectation,← expect_eq_sum_div_card]
  apply expect_le_expect
  intro o ho
  let X := (chainOfOrders o.1).row 0
  let Y := (chainOfOrders o.2).row 0
  have hXY : Disjoint X Y := (mem_filter.mp ho).2
  have hC : C (orderedPrefix o.1.1 b.K ∪ orderedPrefix o.2.1 b.K)
        (orderedPrefix o.1.2 b.g ∪ orderedPrefix o.2.2 b.g) =
      B (X ∪ Y)-2*μ-score c (X ∪ Y) := by
    dsimp only [X,Y,C]
    rw [central_order_row_coordinates hm o.1,central_order_row_coordinates hm o.2,
      central_rows_union_coordinates hm]
  have hScore : score c (X ∪ Y) = score c X+score c Y := sum_union hXY
  have he (u v : Fin f.count) :
      (f.cutoff o.1 u : ℝ)-μ-score c X+((f.cutoff o.2 v : ℝ)-μ-score c Y)-
        C (orderedPrefix o.1.1 b.K ∪ orderedPrefix o.2.1 b.K)
          (orderedPrefix o.1.2 b.g ∪ orderedPrefix o.2.2 b.g) =
      (f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ)-B (X ∪ Y) := by
    rw [hC,hScore]
    ring
  change (∑ u, ∑ v, f.weight u*f.weight v*
    (((f.cutoff o.1 u : ℝ)-μ-score c X)+((f.cutoff o.2 v : ℝ)-μ-score c Y)-
      C (orderedPrefix o.1.1 b.K ∪ orderedPrefix o.2.1 b.K)
        (orderedPrefix o.1.2 b.g ∪ orderedPrefix o.2.2 b.g))^2) ≤ _
  simp only [he]
  apply le_add_of_nonneg_right
  exact sum_nonneg (fun z _ => div_nonneg (sum_nonneg (fun A _ => sq_nonneg _)) (by positivity))

end WindowRanks
