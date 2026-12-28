module

public import Joined.NodeEvalParent

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_eval_upper {m N n : ℕ} (A : ArtificialOrder m N n) (F : Row n)
    (a : ℕ) (p : AdjacentRankCap) :
    nodeEval A F a p (fun i => (i:ℝ)) ≤
      𝔼 π : OrderPair m N, (artificialCappedBlock A F a p true π 0 0:ℝ) := by
  let f (d : Bool) (π : OrderPair m N) := (artificialCappedBlock A F a p d π 0 0:ℝ)
  have h : (𝔼 π, f false π) ≤ 𝔼 π, f true π := by
    apply expect_le_expect
    intro π _
    unfold f artificialCappedBlock
    simp only [Bool.false_eq_true,ite_false,ite_true]
    exact_mod_cast min_le_min le_rfl (show A.lo a + (p.cutoff:ℤ) + 0 ≤ A.lo a + p.cutoff + 1 by omega)
  unfold nodeEval
  simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true]
  simp only [expect_eq_sum_div_card,card_univ,f] at h ⊢
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr p.normalized.2)]

end Window.Pairs
