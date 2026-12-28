module

public import Joined.RankEnergyEq

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeRaw {m N n : ℕ} (A : ArtificialOrder m N n) (R : Row n)
    (a : ℕ) (π : OrderPair m N) : ℤ :=
  lastPassing (A.lo a) (A.hi a) (fun z => A.test a
    (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
      0 0 (a*A.K) (a*A.g-R.card) z ∪ R))

theorem node_eval_parent {m N n : ℕ} (A : ArtificialOrder m N n) (R : Row n)
    (a : ℕ) (p q : AdjacentRankCap) (k : ℤ) (hk : A.lo a ≤ k)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    let W := pairedCapWeight (m := m) (N := N) p.weight q.weight
    let r : AdjacentRankCap := ⟨(k-A.lo a).toNat,θ,hθ⟩
    let w (o : GreedyOrderPair m N × Bool) := W o.1 * (if o.2 then θ else 1-θ)
    let T (o : GreedyOrderPair m N × Bool) := min (nodeRaw A R a o.1.2) (k + if o.2 then 1 else 0)
    ∀ f : ℤ → ℝ, (∑ o, w o * f (T o)) = nodeEval A R a r f := by
  intro W r w T f
  have he (F : OrderPair m N → ℝ) :
      (∑ x, W x * F x.2) = 𝔼 π, F π := by
    unfold W
    rw [pairedCapWeight_expect]
    dsimp only
    simp only [← sum_mul,← mul_sum,(cap_coin_normalized _ p.normalized).2,
      (cap_coin_normalized _ q.normalized).2,one_mul]
  unfold nodeEval
  simp_rw [← Fintype.expect_eq_sum_div_card]
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have ht (x : GreedyOrderPair m N) :
      T (x,i) = artificialCappedBlock A R a r i x.2 0 0 := by
    simp only [T,artificialCappedBlock,nodeRaw,r,Int.toNat_of_nonneg (sub_nonneg.mpr hk),
      add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right]
  simp only [ht,w,mul_right_comm (W _) (if i then θ else 1-θ)]
  rw [← sum_mul,he (fun π => f (artificialCappedBlock A R a r i π 0 0)),mul_comm]
  rfl

end Window.Pairs
