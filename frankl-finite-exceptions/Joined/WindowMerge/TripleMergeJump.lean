module

public import Joined.WindowMerge.TripleJumpOperator

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private theorem triple_center_left (J : Fin 3 → Fin 3 → ℝ) (μ ν f g : Fin 3 → ℝ)
    (hmass : ∑ a, μ a = 1) (hcol : ∀ b, ∑ a, J a b = ν b)
    (hg : ∑ b, ν b*g b = 0) :
    let c := ∑ a, μ a*f a
    let f₀ := fun a => f a-c
    (∑ a, μ a*f₀ a) = 0 ∧
      finiteMarginalL2 μ f₀ ≤ finiteMarginalL2 μ f ∧
      (∑ a, ∑ b, J a b*f a*g b) = ∑ a, ∑ b, J a b*f₀ a*g b := by
  let c := ∑ a, μ a*f a
  let f₀ (a : Fin 3) := f a-c
  change (∑ a, μ a*f₀ a) = 0 ∧ _
  constructor
  · simp only [f₀,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hmass,one_mul,sub_self,c]
  constructor
  · apply Real.sqrt_le_sqrt
    have h (a : Fin 3) : μ a*(f₀ a)^2 =
        μ a*(f a)^2-2*c*(μ a*f a)+μ a*c^2 := by dsimp [f₀]; ring
    calc
      _ = ∑ a, (μ a*(f a)^2-2*c*(μ a*f a)+μ a*c^2) :=
        Finset.sum_congr rfl fun a _ => h a
      _ = (∑ a, μ a*(f a)^2)-2*c*c+c^2 := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hmass,one_mul]
      _ ≤ _ := by nlinarith only [sq_nonneg c]
  · change (∑ a, ∑ b, J a b*f a*g b) = ∑ a, ∑ b, J a b*f₀ a*g b
    have h (a b : Fin 3) :
        J a b*f₀ a*g b = J a b*f a*g b-c*(J a b*g b) := by dsimp [f₀]; ring
    simp only [h,Finset.sum_sub_distrib,← Finset.mul_sum]
    have he : (∑ a, ∑ b, J a b*g b) = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,hcol,hg]
    rw [he,mul_zero,sub_zero]

theorem triple_joint_correlation_right (J : Fin 3 → Fin 3 → ℝ) (μ ν f g : Fin 3 → ℝ)
    (hdiag : ∀ a, J a a = 0)
    (hclose : ∀ a b, a ≠ b → |J a b-1/6| ≤ 1/200)
    (hrow : ∀ a, ∑ b, J a b = μ a) (hcol : ∀ b, ∑ a, J a b = ν b)
    (hmass : ∑ a, μ a = 1) (hg : ∑ b, ν b*g b = 0) :
    |∑ a, ∑ b, J a b*f a*g b| ≤ (3/5)*finiteMarginalL2 μ f*finiteMarginalL2 ν g := by
  let c := ∑ a, μ a*f a
  let f₀ (a : Fin 3) := f a-c
  obtain ⟨hf₀,hnorm,he⟩ := triple_center_left J μ ν f g hmass hcol hg
  change (∑ a, μ a*f₀ a) = 0 at hf₀
  change finiteMarginalL2 μ f₀ ≤ finiteMarginalL2 μ f at hnorm
  change (∑ a, ∑ b, J a b*f a*g b) = ∑ a, ∑ b, J a b*f₀ a*g b at he
  have hr (a : Fin 3) : (∑ b ∈ Finset.univ.erase a, J a b) = μ a := by
    rw [← hrow a,← Finset.sum_erase_add Finset.univ (J a) (Finset.mem_univ a),hdiag,add_zero]
  have hc (b : Fin 3) : (∑ a ∈ Finset.univ.erase b, J a b) = ν b := by
    rw [← hcol b,← Finset.sum_erase_add Finset.univ (fun a => J a b) (Finset.mem_univ b),hdiag,add_zero]
  have hfull (a : Fin 3) : (∑ b, J a b*f₀ a*g b) = ∑ b ∈ Finset.univ.erase a, J a b*f₀ a*g b := by
    rw [← Finset.sum_erase_add Finset.univ (fun b => J a b*f₀ a*g b) (Finset.mem_univ a)]
    simp only [hdiag,zero_mul,add_zero]
  have h := triple_perturbed_correlation J f₀ g hclose (by simpa only [hr] using hf₀)
    (by simpa only [hc] using hg)
  simp only [hr,hc] at h
  change _ ≤ (3/5)*finiteMarginalL2 μ f₀*finiteMarginalL2 ν g at h
  rw [he]
  simp only [hfull]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm
    (by norm_num : 0 ≤ (3/5:ℝ))) (Real.sqrt_nonneg _))

/-- The L² jump bound for independent uniformly ordered triples with
perturbed off-diagonal masses. This is the normalized kernel of the
mixed term in §13.3. -/
theorem triple_product_jump_L2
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
    vectorL2 (matrixAct (repeatedJumpKernel n T K) g) ≤ 80*κ*τ*vectorL2 g := by
  let T := fun i => normalizedJoint (μ i) (ν i) (J i)
  let K := fun i => normalizedJoint (μ i) (ν i) (tripleJumpKernel (v i) κ)
  have hμ' (i a) : 0 < μ i a := (by norm_num : (0:ℝ) < 1/4).trans_le (hμ i a)
  have hν' (i a) : 0 < ν i a := (by norm_num : (0:ℝ) < 1/4).trans_le (hν i a)
  have hνmass (i) : ∑ a, ν i a = 1 := by
    simp only [← hcol i]
    rw [Finset.sum_comm]
    simp only [hrow,hmass]
  have hE : 0 ≤ 32*κ*τ := by positivity
  have h := repeated_jump_kernel_bound (32*κ*τ) (3/5) hE (by norm_num) (by norm_num)
    n T K (fun i a => Real.sqrt (μ i a)) (fun i b => Real.sqrt (ν i b))
    (fun i => by simp only [vectorEnergy,Real.sq_sqrt (hμ' _ _).le,hmass])
    (fun i => by simp only [vectorEnergy,Real.sq_sqrt (hν' _ _).le,hνmass])
    (fun i => normalized_joint_mean (μ i) (ν i) (J i) (fun a => (hμ' i a).le) (fun b => (hν' i b).le)
      (hJ i) (hrow i) (hcol i))
    (fun i => triple_jump_annihilates_mean (v i) (μ i) (ν i) κ (hμ' i) (hν' i))
    (fun i => normalized_joint_contraction (μ i) (ν i) (J i) (fun a => (hμ' i a).le)
      (fun b => (hν' i b).le) (hJ i) (hrow i) (hcol i))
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
  change vectorL2 (matrixAct (repeatedJumpKernel n T K) g) ≤ _
  exact h.trans_eq (by ring)

end
end WindowMerge
