module

public import Joined.NodeDesignRanks
public import Joined.NodeStep
public import Joined.TrialReadLaw

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeDeviation {n : ℕ} (D : Family n) (i : ℤ) (X : Row n) : ℝ :=
  |(if X ∈ D then (1:ℝ) else 0) - baseline i|

theorem node_trial_moment {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (F : Row n) (K g L M : ℕ) (D : Family n) (A : Row m) (B : Row N)
    (ha : A.card = K) (hb : B.card+F.card = g) :
    trialCutoffAverage A B (-(M:ℤ)) L (nodeTrial σ τ F M D) (fun i => (i.natAbs:ℝ)^16) =
      ∑ i ∈ Ioc (-(M:ℤ)) L, nodePoolMean σ τ F K g 1 i (nodeDeviation D i) * nodeStep 16 i := by
  classical
  unfold trialCutoffAverage
  simp only [Int.natAbs_zero,Nat.cast_zero,zero_pow (by decide : (16:ℕ) ≠ 0),zero_add]
  refine sum_congr rfl fun i hi => ?_
  have hne := (mem_Ioc.mp hi).1.ne'
  have he (X : Row m) (Y : Row N) :
      ((if nodeTrial σ τ F M D i X Y then (1:ℝ) else 0) - baseline i) =
        (if i ≤ 0 then (-1:ℝ) else 1)*nodeDeviation D i (X.map σ ∪ Y.map τ ∪ F) := by
    simp only [nodeTrial,decide_eq_true_eq,hne,false_or,nodeDeviation,baseline]
    split_ifs <;> norm_num
  simp only [trialAtRank,he,LastTools.smean_mul_left,nodePoolMean,one_mul,Nat.cast_one,ha,
    show B.card = g-F.card by omega,(node_step i).2]
  split <;> ring

end Window.Pairs
