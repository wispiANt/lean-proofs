module

public import Joined.RankEnergyEq

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_eval_children {m N n : ℕ} (A : ArtificialOrder m N n) (R S : Row n)
    (a b : ℕ) (p q : AdjacentRankCap) :
    let W := pairedCapWeight (m := m) (N := N) p.weight q.weight
    (∀ f : ℤ → ℝ, (∑ x, W x * f (artificialCappedBlock A R a p x.1.1 x.2 0 0)) =
      nodeEval A R a p f) ∧
    (∀ f : ℤ → ℝ, (∑ x, W x * f (artificialCappedBlock A S b q x.1.2 x.2 0 0)) =
      nodeEval A S b q f) := by
  intro W
  constructor
  · intro f
    unfold W nodeEval
    simp_rw [← Fintype.expect_eq_sum_div_card]
    rw [pairedCapWeight_expect]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← sum_mul,← mul_sum,(cap_coin_normalized _ q.normalized).2,mul_one]
  · intro f
    unfold W nodeEval
    simp_rw [← Fintype.expect_eq_sum_div_card]
    rw [pairedCapWeight_expect,sum_comm]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← sum_mul,← sum_mul,(cap_coin_normalized _ p.normalized).2,one_mul]

end Window.Pairs
