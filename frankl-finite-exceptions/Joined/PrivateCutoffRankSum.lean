module

public import Joined.CentralPairResizeLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- A private cutoff is the centered sum of its actual passing bits
along the full feasible clip. -/
theorem private_cutoff_centered_rank_sum {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (o : ChainOrders b) (u : Fin f.count) :
    (f.cutoff o u : ℝ) = ∑ j ∈ Ioc (-(M : ℤ)) (M : ℤ),
      ((if f.test u j ((chainOfOrders o).row j) then (1 : ℝ) else 0)-
        (if j ≤ 0 then 1 else 0)) := by
  classical
  let J := Ioc (-(M : ℤ)) (M : ℤ)
  have ht := hf.2.2 u
  obtain ⟨hLo,hHi⟩ := clippedCutoff_bounds (-(M : ℤ)) L ht.2.2.2.2.2.2.1
    (fun j => f.test u j ((chainOfOrders o).row j) = true)
  change -(M : ℤ) ≤ f.cutoff o u at hLo
  change f.cutoff o u ≤ L at hHi
  have hzero := cutoff_as_survival_sum (-(M : ℤ)) (M : ℤ) 0 (by omega) (by omega)
  have hcut := cutoff_as_survival_sum (-(M : ℤ)) (M : ℤ) (f.cutoff o u)
    hLo (hHi.trans ht.2.2.2.2.2.2.2.1)
  change (f.cutoff o u : ℝ) = ∑ j ∈ J, _
  have he : (∑ j ∈ J, if j ≤ f.cutoff o u then (1 : ℝ) else 0) =
      ∑ j ∈ J, if f.test u j ((chainOfOrders o).row j) then (1 : ℝ) else 0 := by
    exact sum_congr rfl fun j hj => if_congr (clipped_chain_survival f hf o u j (mem_Ioc.mp hj).1)
      rfl rfl
  rw [sum_sub_distrib,← he]
  change (f.cutoff o u : ℝ) = _ + _ at hcut
  dsimp only [J]
  push_cast at hcut hzero
  linear_combination hcut - hzero

/-- Averaging the private coin converts the centered cutoff sum to the
same rank sum of the private passing probabilities. -/
theorem private_cutoff_rank_mean {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (o : ChainOrders b) :
    (∑ u, f.weight u*(f.cutoff o u : ℝ)) =
      ∑ j ∈ Ioc (-(M : ℤ)) (M : ℤ),
        (private_rank_mean f j ((chainOfOrders o).row j)-(if j ≤ 0 then 1 else 0)) := by
  simp only [private_cutoff_centered_rank_sum f hf,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  simp only [private_rank_mean,mul_sub,sum_sub_distrib,← sum_mul,hf.2.1,one_mul]

end WindowRanks
