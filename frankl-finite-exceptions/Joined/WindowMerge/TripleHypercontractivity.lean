module

public import Joined.WindowMerge.JumpHypercontractivity
public import Joined.WindowMerge.TripleMergeJump

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- The conditional triple jump operator satisfies the L² to L^(17/8)
estimate in §13.3, with constants uniform in the triple count. -/
theorem triple_product_jump_hypercontractive
    (n : ℕ) (J : Fin n → Fin 3 → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
    (μ ν : Fin n → Fin 3 → ℝ) (κ τ : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hv : ∀ i a, |v i a| ≤ τ)
    (hJ : ∀ i a b, 0 ≤ J i a b) (hdiag : ∀ i a, J i a a = 0)
    (hclose : ∀ i a b, a ≠ b → |J i a b-1/6| ≤ 1/200)
    (hrow : ∀ i a, ∑ b, J i a b = μ i a) (hcol : ∀ i b, ∑ a, J i a b = ν i b)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (hμ : ∀ i a, 1/4 ≤ μ i a) (hν : ∀ i b, 1/4 ≤ ν i b)
    (g : RepeatedStates (Fin 3) n → ℝ) :
    let T := fun i => normalizedJoint (μ i) (ν i) (J i)
    let K := fun i => normalizedJoint (μ i) (ν i) (tripleJumpKernel (v i) κ)
    let W := repeatedWeight n μ
    let f := unweightTest W (matrixAct (repeatedJumpKernel n T K) g)
    (∑ a, W a*|f a|^(17/8:ℝ))^(16/17:ℝ) ≤ (160*κ*τ)^2*vectorEnergy g := by
  let T := fun i => normalizedJoint (μ i) (ν i) (J i)
  let K := fun i => normalizedJoint (μ i) (ν i) (tripleJumpKernel (v i) κ)
  have hμ' (i a) : 0 < μ i a := (by norm_num : (0:ℝ) < 1/4).trans_le (hμ i a)
  have hν' (i a) : 0 < ν i a := (by norm_num : (0:ℝ) < 1/4).trans_le (hν i a)
  have hνmass (i) : ∑ a, ν i a = 1 := by
    simp only [← hcol i]
    rw [Finset.sum_comm]
    simp only [hrow,hmass]
  have hE : 0 ≤ 32*κ*τ := by positivity
  have h := repeated_jump_hypercontractive n μ (fun i b => Real.sqrt (ν i b)) T K
    (32*κ*τ) hE hμ hmass
    (fun i => by simp only [vectorEnergy,Real.sq_sqrt (hν' _ _).le,hνmass])
    (fun i => normalized_joint_mean (μ i) (ν i) (J i) (fun a => (hμ' i a).le) (fun b => (hν' i b).le)
      (hJ i) (hrow i) (hcol i))
    (fun i => triple_jump_annihilates_mean (v i) (μ i) (ν i) κ (hμ' i) (hν' i))
    (fun i => normalized_joint_centered_bound (μ i) (ν i) (J i) (3/5) (fun a => (hμ' i a).le)
      (fun b => (hν' i b).le) (by norm_num)
      (fun f g hg => triple_joint_correlation_right (J i) (μ i) (ν i) f g
        (hdiag i) (hclose i) (hrow i) (hcol i) (hmass i) hg))
    (fun i f => by
      have hh := normalized_joint_difference_bound (μ i) (ν i) (tripleJumpKernel (v i) κ) 0
        (32*κ*τ) (fun a => (hμ' i a).le) (fun b => (hν' i b).le) hE
        (fun f g => by simpa using triple_jump_kernel_L2 (v i) f g (μ i) (ν i) κ τ hκ hτ (hv i) (hμ i) (hν i)) f
      have hz : normalizedJoint (μ i) (ν i) 0 = 0 := by funext a b; simp [normalizedJoint]
      simpa only [K,hz,sub_zero] using hh) g
  exact h.trans_eq (by ring)

end
end WindowMerge
