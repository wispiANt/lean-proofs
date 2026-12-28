module

public import Joined.Tree.ActualPrivateMarginal

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The private cutoff given its actual unordered central row has
the ordinary single-row cutoff law with that same central row. -/
theorem private_trial_cutoff_conditional_marginal {m N n : ℕ} (A : CompletedOrderData m N n)
    (b : Bool) (U : Row m) (V : Row N)
    (hroomI : 2*A.K+4*A.M ≤ m) (hroomO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M) (F : ℤ → ℝ) :
    (𝔼 p ∈ privateTrialOrders A.K A.g b U V, F (privateTrialCutoff A b p)) =
      𝔼 p ∈ privateTrialOrders A.K A.g false U V, F (A.clippedCutoff 1 p) := by
  obtain ⟨θ,hθ⟩ := private_trial_cutoff_relabel A b hroomI hroomO hclip
  have hmem (p : OrderPair m N) : p ∈ privateTrialOrders A.K A.g b U V ↔
      p*θ ∈ privateTrialOrders A.K A.g false U V := by
    simp only [privateTrialOrders,mem_product,mem_filter,mem_univ,true_and,(hθ p).2.1,(hθ p).2.2]
  refine expect_nbij (· * θ) (fun p hp => (hmem p).mp hp) (fun p _ => congrArg F (hθ p).1)
    (fun _ _ _ _ h => mul_right_cancel h) ?_
  intro p hp
  refine ⟨p*θ⁻¹,(hmem _).mpr ?_,inv_mul_cancel_right p θ⟩
  rw [inv_mul_cancel_right]
  exact hp

/-- The conditional law of the cutoff sum uses the two complementary
central rows, each with its own ordinary private cutoff law. -/
noncomputable def centralCutoffSumAverage {m N n : ℕ} (A : CompletedOrderData m N n)
    (U : Row m) (V : Row N) (F : ℤ → ℝ) : ℝ :=
  letI : CharZero ℝ := Last.Lev.averagingCharZero
  𝔼 X ∈ U.powersetCard A.K, 𝔼 Y ∈ V.powersetCard A.g,
    𝔼 p ∈ privateTrialOrders A.K A.g false X Y,
      𝔼 q ∈ privateTrialOrders A.K A.g false (U \ X) (V \ Y),
        F (A.clippedCutoff 1 p + A.clippedCutoff 1 q)

set_option maxHeartbeats 520000 in
theorem conditional_private_cutoff_sum_law {m N n : ℕ} (A : CompletedOrderData m N n)
    (U : Row m) (V : Row N) (hu : U ∈ slice m (2*A.K)) (hv : V ∈ slice N (2*A.g))
    (hroomI : 2*A.K+4*A.M ≤ m) (hroomO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M)
    (F : ℤ → ℝ) :
    let I := orderInterval (Function.Embedding.refl (Fin m)) 0 (2*A.K)
    let O := orderInterval (Function.Embedding.refl (Fin N)) 0 (2*A.g)
    let S := ((univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • I = U)) ×ˢ
      ((univ : Finset (Equiv.Perm (Fin N))).filter (fun p => p • O = V))
    (𝔼 p ∈ S, 𝔼 r ∈ privateTrialFixers m N A.K A.g false, 𝔼 s ∈ privateTrialFixers m N A.K A.g true,
      F (privateTrialCutoff A false (p*r) + privateTrialCutoff A true (p*s))) =
      centralCutoffSumAverage A U V F := by
  intro I O S
  calc
    _ = 𝔼 X ∈ U.powersetCard A.K, 𝔼 Y ∈ V.powersetCard A.g,
        𝔼 p ∈ privateTrialOrders A.K A.g false X Y,
          𝔼 q ∈ privateTrialOrders A.K A.g true (U \ X) (V \ Y),
            F (privateTrialCutoff A false p+privateTrialCutoff A true q) :=
      conditional_private_trial_law U V hu hv (by omega) (by omega)
        (fun p q => F (privateTrialCutoff A false p+privateTrialCutoff A true q))
    _ = _ := by
      refine expect_congr rfl fun X _ => expect_congr rfl fun Y _ => ?_
      calc
        _ = 𝔼 p ∈ privateTrialOrders A.K A.g false X Y,
            𝔼 q ∈ privateTrialOrders A.K A.g false (U \ X) (V \ Y),
              F (privateTrialCutoff A false p + A.clippedCutoff 1 q) :=
          expect_congr rfl fun p _ => private_trial_cutoff_conditional_marginal A true (U \ X) (V \ Y)
            hroomI hroomO hclip (fun z => F (privateTrialCutoff A false p+z))
        _ = _ := private_trial_cutoff_conditional_marginal A false X Y hroomI hroomO hclip
            (fun z => 𝔼 q ∈ privateTrialOrders A.K A.g false (U \ X) (V \ Y), F (z+A.clippedCutoff 1 q))

end WindowTree
