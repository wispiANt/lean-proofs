module

public import Joined.Tree.ActualDesignatedTopGroups

@[expose] public section

open Finset Window WindowMerge LastTools
open scoped BigOperators Pointwise

namespace WindowTree

/-- Place the normalized tilted failure of a real cyclic node
in the unit of the completed forest's local moment allowance. -/
theorem actual_marked_failure_moment_budget {m N n mFree nFree : ℕ}
    (M : Row m) (T : Row N) (F : OrderPair m N → CompletedOrderData mFree nFree n)
    (labels : OrderPair m N → Row n) (w : Fin m → ℝ) (u : Fin N → ℝ)
    (hw : ∀ x, 0 < w x) (hu : ∀ y, 0 < u y)
    (b : ℕ) (δ κ h C : ℝ) (hδ : 0 < δ) (hh : 2 ≤ h) (hC : 0 ≤ C)
    (hsmall : (δ^(κ/4))^(2/h : ℝ) ≤ 1/2) :
    let W (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M,w x
    let Z (ρ : Equiv.Perm (Fin N)) := ∏ x ∈ ρ • T,u x
    let p := ∑ π, markedForestWeight M T w u π*designatedFailure (F π) (labels π) b
    (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
      W π*Z ρ*designatedFailure (F (π,ρ)) (labels (π,ρ)) b)/((𝔼 π, W π)*(𝔼 ρ, Z ρ)) ≤ 2*(δ^(κ/4))^b →
    C*(b : ℝ)^2*p^(2/h : ℝ) ≤ (2*C)*b := by
  intro W Z p hbound
  obtain ⟨hpos,_,hmean⟩ := designated_normalized_experiment M T w u hw hu
  have hp : 0 ≤ p := sum_nonneg fun π _ => mul_nonneg (hpos π).le (by
    unfold designatedFailure
    exact expect_nonneg fun _ _ => by split <;> norm_num)
  have hp' : p ≤ 2*(δ^(κ/4))^b := (hmean (fun π => designatedFailure (F π) (labels π) b)).trans_le hbound
  exact marked_repair_moment_point b p δ κ h C hδ hh hC hp hsmall hp'

end WindowTree
