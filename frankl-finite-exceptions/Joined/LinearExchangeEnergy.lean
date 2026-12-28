module

public import Joined.FirstStopSampleMoment
public import Joined.HiddenExchangeAggregate

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The ordered exchange sum of a centered linear score is exactly
minus twice the population size times that score. -/
theorem centered_linear_exchange_sum {n : ℕ} (c : Fin n → ℝ)
    (hc : ∑ x, c x = 0) (X : Row n) :
    hiddenExchangeSum (score c) X = -(2*(n : ℝ))*score c X := by
  classical
  have hStep (x : Fin n) (hx : x ∈ X) (y : Fin n) (hy : y ∈ Xᶜ) :
      score c (rightShift X x y)-score c X = c y-c x := by
    have hy' : y ∉ X := mem_compl.mp hy
    have hY : y ∉ X.erase x := fun h => hy' (mem_of_mem_erase h)
    have hErase : (∑ z ∈ X.erase x, c z)+c x = ∑ z ∈ X, c z := sum_erase_add _ _ hx
    unfold rightShift score
    rw [sum_insert hY]
    linarith
  have H := field_swap_increment_sum (score c) X id rfl
  simp only [id_eq] at H
  rw [hiddenExchangeSum,H,sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => hStep x hx y hy))]
  have hCompl : (∑ y ∈ Xᶜ, c y) = -(score c X) := by
    have H' := sum_add_sum_compl X c
    unfold score
    linarith only [H',hc]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,hCompl,← mul_sum,card_compl,Fintype.card_fin]
  change _ = -(2*(n : ℝ))*score c X
  have hCard := card_le_univ X
  rw [Fintype.card_fin] at hCard
  rw [Nat.cast_sub hCard]
  unfold score
  ring

end WindowRanks
