module

public import Joined.Tree.RepartitionSeedHistory

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- An integrand averaged over the independent ordinary cutoff
completions at a specified split of a central union. -/
noncomputable def privateCutoffAtSplit {m N n : ℕ} (A : CompletedOrderData m N n)
    (U X : RowPair m N) (F : ℤ → ℝ) : ℝ :=
  letI : CharZero ℝ := Last.Lev.averagingCharZero
  𝔼 p ∈ privateTrialOrders A.K A.g false X.1 X.2,
    𝔼 q ∈ privateTrialOrders A.K A.g false (U.1 \ X.1) (U.2 \ X.2),
      F (A.clippedCutoff 1 p+A.clippedCutoff 1 q)

/-- Two fixed-union private trials may be averaged by their
independent half choices before their ordinary row completions. -/
theorem private_cutoff_disagreement_by_split {m N n : ℕ} (A : CompletedOrderData m N n)
    (hI : 2*A.K+4*A.M ≤ m) (hO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M) :
    (𝔼 U ∈ slice m (2*A.K), 𝔼 V ∈ slice N (2*A.g),
      𝔼 X ∈ U.powersetCard A.K, 𝔼 Y ∈ V.powersetCard A.g,
      𝔼 W ∈ U.powersetCard A.K, 𝔼 Z ∈ V.powersetCard A.g,
        privateCutoffAtSplit A (U,V) (X,Y) (fun a =>
          privateCutoffAtSplit A (U,V) (W,Z) (cutoffMismatch a))) =
      privateDisagreementProbability A := by
  rw [actual_private_disagreement_fiber A (by omega) (by omega)]
  refine expect_congr rfl fun U hU => expect_congr rfl fun V hV => ?_
  let t (a : ℤ) := 𝔼 q ∈ centralPrivateTrialFiber A U V, cutoffMismatch a (centralPrivateTrialSum A q)
  have hf : (𝔼 p ∈ centralPrivateTrialFiber A U V, t (centralPrivateTrialSum A p)) =
      centralCutoffSumAverage A U V t :=
    central_private_trial_fiber_law A U V hU hV hI hO hclip t
  change _ = 𝔼 p ∈ centralPrivateTrialFiber A U V, t (centralPrivateTrialSum A p)
  rw [hf]
  let G (X Y : RowPair m N) := privateCutoffAtSplit A (U,V) X
    (fun a => privateCutoffAtSplit A (U,V) Y (cutoffMismatch a))
  have ht (a : ℤ) : t a =
      𝔼 W ∈ U.powersetCard A.K, 𝔼 Z ∈ V.powersetCard A.g,
        privateCutoffAtSplit A (U,V) (W,Z) (cutoffMismatch a) :=
    central_private_trial_fiber_law A U V hU hV hI hO hclip (cutoffMismatch a)
  refine expect_congr rfl fun X _ => expect_congr rfl fun Y _ => ?_
  change (𝔼 W ∈ U.powersetCard A.K, 𝔼 Z ∈ V.powersetCard A.g, G (X,Y) (W,Z)) =
      privateCutoffAtSplit A (U,V) (X,Y) t
  dsimp only [G,privateCutoffAtSplit]
  calc
    _ = 𝔼 W ∈ U.powersetCard A.K, 𝔼 p ∈ privateTrialOrders A.K A.g false X Y,
        𝔼 Z ∈ V.powersetCard A.g, 𝔼 q ∈ privateTrialOrders A.K A.g false (U \ X) (V \ Y),
          privateCutoffAtSplit A (U,V) (W,Z) (cutoffMismatch (A.clippedCutoff 1 p+A.clippedCutoff 1 q)) := by
      exact expect_congr rfl fun W _ => expect_comm ..
    _ = _ := by
      rw [expect_comm]
      refine expect_congr rfl fun p _ => ?_
      rw [expect_congr rfl (fun W _ => expect_comm (V.powersetCard A.g) _ _),expect_comm]
      exact expect_congr rfl fun q _ => (ht (A.clippedCutoff 1 p+A.clippedCutoff 1 q)).symm

set_option maxHeartbeats 1200000 in
/-- At a complete pair move, two independent private continuations
of the two splits pay exactly the previously estimated disagreement
probability. This applies to every allowed positional state. -/
theorem repartition_private_pair_cost {m N n : ℕ} (A : CompletedOrderData m N n)
    (X Y : RowPair m N) (hx₁ : X.1 ∈ slice m A.K) (hx₂ : X.2 ∈ slice N A.g)
    (hy₁ : Y.1 ∈ slice m A.K) (hy₂ : Y.2 ∈ slice N A.g)
    (hd₁ : Disjoint X.1 Y.1) (hd₂ : Disjoint X.2 Y.2)
    (hI : 2*A.K+4*A.M ≤ m) (hO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M) :
    (𝔼 p : Equiv.Perm (Fin m), 𝔼 q : Equiv.Perm (Fin N),
      𝔼 B ∈ (X.1∪Y.1).powersetCard A.K, 𝔼 C ∈ (X.2∪Y.2).powersetCard A.g,
        let U : RowPair m N := (p • (X.1∪Y.1),q • (X.2∪Y.2))
        privateCutoffAtSplit A U (p • X.1,q • X.2) (fun a =>
          privateCutoffAtSplit A U (p • B,q • C) (cutoffMismatch a))) = privateDisagreementProbability A := by
  let f (U X Y : RowPair m N) := privateCutoffAtSplit A U X (fun a =>
    privateCutoffAtSplit A U Y (cutoffMismatch a))
  change (𝔼 p : Equiv.Perm (Fin m), 𝔼 q : Equiv.Perm (Fin N),
    𝔼 B ∈ (X.1∪Y.1).powersetCard A.K, 𝔼 C ∈ (X.2∪Y.2).powersetCard A.g,
      f (p • (X.1∪Y.1),q • (X.2∪Y.2)) (p • X.1,q • X.2) (p • B,q • C)) = _
  exact (repartition_product_stage_law X Y hx₁ hy₁ hd₁ hx₂ hy₂ hd₂ f).trans
    (private_cutoff_disagreement_by_split A hI hO hclip)

end WindowTree
