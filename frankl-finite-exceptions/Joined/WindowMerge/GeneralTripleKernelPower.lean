module

public import Joined.WindowMerge.JointAnnihilation
public import Joined.WindowMerge.JumpHypercontractivity
public import Joined.WindowMerge.JumpProductMarginals

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- The conditional triple jump operator satisfies the L² to L^(17/8)
estimate in §13.3, with constants uniform in the triple count. -/
theorem triple_product_general_kernel_power
    (n : ℕ) (J K : Fin n → Fin 3 → Fin 3 → ℝ)
    (μ ν : Fin n → Fin 3 → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hJ : ∀ i a b, 0 ≤ J i a b) (hdiag : ∀ i a, J i a a = 0)
    (hclose : ∀ i a b, a ≠ b → |J i a b-1/6| ≤ 1/200)
    (hrow : ∀ i a, ∑ b, J i a b = μ i a) (hcol : ∀ i b, ∑ a, J i a b = ν i b)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (hμ : ∀ i a, 1/4 ≤ μ i a) (hν : ∀ i b, 1/4 ≤ ν i b)
    (hKr : ∀ i a, ∑ b, K i a b = 0) (hKc : ∀ i b, ∑ a, K i a b = 0)
    (hKb : ∀ i f g, |∑ a, ∑ b, K i a b*f a*g b| ≤
      E*finiteMarginalL2 (μ i) f*finiteMarginalL2 (ν i) g)
    (g : RepeatedStates (Fin 3) n → ℝ) :
    let T := fun i => normalizedJoint (μ i) (ν i) (J i)
    let K' := fun i => normalizedJoint (μ i) (ν i) (K i)
    let W := repeatedWeight n μ
    let f := unweightTest W (matrixAct (repeatedJumpKernel n T K') g)
    (∑ a, W a*|f a|^(17/8:ℝ))^(16/17:ℝ) ≤ (5*E)^2*vectorEnergy g := by
  let T := fun i => normalizedJoint (μ i) (ν i) (J i)
  let K' := fun i => normalizedJoint (μ i) (ν i) (K i)
  have hμ' (i a) : 0 < μ i a := (by norm_num : (0:ℝ) < 1/4).trans_le (hμ i a)
  have hν' (i a) : 0 < ν i a := (by norm_num : (0:ℝ) < 1/4).trans_le (hν i a)
  have hνmass (i) : ∑ a, ν i a = 1 := by
    simp only [← hcol i]
    rw [Finset.sum_comm]
    simp only [hrow,hmass]
  have h := repeated_jump_hypercontractive n μ (fun i b => Real.sqrt (ν i b)) T K'
    E hE hμ hmass
    (fun i => by simp only [vectorEnergy,Real.sq_sqrt (hν' _ _).le,hνmass])
    (fun i => normalized_joint_mean (μ i) (ν i) (J i) (fun a => (hμ' i a).le) (fun b => (hν' i b).le)
      (hJ i) (hrow i) (hcol i))
    (fun i => normalized_joint_annihilates_mean (μ i) (ν i) (K i) (hμ' i) (hν' i) (hKr i) (hKc i))
    (fun i => normalized_joint_centered_bound (μ i) (ν i) (J i) (3/5) (fun a => (hμ' i a).le)
      (fun b => (hν' i b).le) (by norm_num)
      (fun f g hg => triple_joint_correlation_right (J i) (μ i) (ν i) f g
        (hdiag i) (hclose i) (hrow i) (hcol i) (hmass i) hg))
    (fun i f => by
      have hh := normalized_joint_difference_bound (μ i) (ν i) (K i) 0
        E (fun a => (hμ' i a).le) (fun b => (hν' i b).le) hE
        (fun f g => by simpa using hKb i f g) f
      have hz : normalizedJoint (μ i) (ν i) 0 = 0 := by funext a b; simp [normalizedJoint]
      simpa only [K',hz,sub_zero] using hh) g
  exact h


theorem triple_product_general_mixed_bound
    (n : ℕ) (J K : Fin n → Fin 3 → Fin 3 → ℝ)
    (μ ν : Fin n → Fin 3 → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hJ : ∀ i a b, 0 ≤ J i a b) (hdiag : ∀ i a, J i a a = 0)
    (hclose : ∀ i a b, a ≠ b → |J i a b-1/6| ≤ 1/200)
    (hrow : ∀ i a, ∑ b, J i a b = μ i a) (hcol : ∀ i b, ∑ a, J i a b = ν i b)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (hμ : ∀ i a, 1/4 ≤ μ i a) (hν : ∀ i b, 1/4 ≤ ν i b)
    (hKr : ∀ i a, ∑ b, K i a b = 0) (hKc : ∀ i b, ∑ a, K i a b = 0)
    (hKb : ∀ i f g, |∑ a, ∑ b, K i a b*f a*g b| ≤
      E*finiteMarginalL2 (μ i) f*finiteMarginalL2 (ν i) g)
    (f g : RepeatedStates (Fin 3) n → ℝ) :
    let U := repeatedWeight n μ
    let V := repeatedWeight n ν
    |∑ a, ∑ b, repeatedJumpKernel n J K a b*f a*g b| ≤
      5*E*(∑ a, U a*|f a|^(17/9:ℝ))^(9/17:ℝ)*finiteMarginalL2 V g := by
  let U := repeatedWeight n μ
  let V := repeatedWeight n ν
  let T := fun i => normalizedJoint (μ i) (ν i) (J i)
  let K' := fun i => normalizedJoint (μ i) (ν i) (K i)
  let g' := weightTest V g
  let Ng := matrixAct (repeatedJumpKernel n T K') g'
  have hμ₀ (i a) : 0 ≤ μ i a := (by norm_num : (0:ℝ) ≤ 1/4).trans (hμ i a)
  have hν₀ (i a) : 0 ≤ ν i a := (by norm_num : (0:ℝ) ≤ 1/4).trans (hν i a)
  have hU : ∀ a, 0 ≤ U a := repeated_weight_nonneg n μ hμ₀
  have hV : ∀ a, 0 ≤ V a := repeated_weight_nonneg n ν hν₀
  have hUs (a) : 0 < U a := repeated_weight_pos n μ
    (fun i a => (by norm_num : (0:ℝ) < 1/4).trans_le (hμ i a)) a
  have hVs (a) : 0 < V a := repeated_weight_pos n ν
    (fun i a => (by norm_num : (0:ℝ) < 1/4).trans_le (hν i a)) a
  have h := triple_product_general_kernel_power n J K μ ν E hE hJ hdiag hclose hrow hcol hmass hμ hν hKr hKc hKb g'
  have hnorm : (∑ a, U a*|unweightTest U Ng a|^(17/8:ℝ))^(8/17:ℝ) ≤
      (5*E)*finiteMarginalL2 V g := by
    have hh := weighted_17_8_norm_bound U (unweightTest U Ng) (5*E) (vectorEnergy g') hU
      (by positivity) (vector_energy_nonneg _) h
    change _ ≤ (5*E)*vectorL2 g' at hh
    rwa [vector_weight_test V g hV] at hh
  have hPairEq :
      (∑ a, ∑ b, repeatedJumpKernel n J K a b*f a*g b) =
        ∑ a, U a*f a*unweightTest U Ng a := by
    have he : Ng = matrixAct (normalizedJoint U V (repeatedJumpKernel n J K)) (weightTest V g) := by
      unfold Ng
      rw [repeated_jump_normalized_joint n J K μ ν hμ₀ hν₀]
    have he' := weighted_joint_pairing U V (repeatedJumpKernel n J K) f g hU hV
      (fun a b hab => False.elim (hab.elim (hUs a).ne' (hVs b).ne'))
    rw [← he] at he'
    rw [← he']
    unfold vectorDot
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weightTest,unweightTest]
    have hUa : 0 < Real.sqrt (U a) := Real.sqrt_pos.2 (hUs a)
    field_simp [hUa.ne']
    rw [Real.sq_sqrt (hU a)]
    ring
  rw [hPairEq]
  exact (weighted_jump_holder U f (unweightTest U Ng) hU).trans
    ((mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg
      (Finset.sum_nonneg fun a _ => mul_nonneg (hU a) (Real.rpow_nonneg (abs_nonneg _) _)) _)).trans_eq (by ring))


theorem triple_indicator_general_mixed_jump
    (n : ℕ) (J K : Fin n → Fin 3 → Fin 3 → ℝ)
    (μ ν : Fin n → Fin 3 → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hJ : ∀ i a b, 0 ≤ J i a b) (hdiag : ∀ i a, J i a a = 0)
    (hclose : ∀ i a b, a ≠ b → |J i a b-1/6| ≤ 1/200)
    (hrow : ∀ i a, ∑ b, J i a b = μ i a) (hcol : ∀ i b, ∑ a, J i a b = ν i b)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (hμ : ∀ i a, 1/4 ≤ μ i a) (hν : ∀ i b, 1/4 ≤ ν i b)
    (hKr : ∀ i a, ∑ b, K i a b = 0) (hKc : ∀ i b, ∑ a, K i a b = 0)
    (hKb : ∀ i f g, |∑ a, ∑ b, K i a b*f a*g b| ≤
      E*finiteMarginalL2 (μ i) f*finiteMarginalL2 (ν i) g)
    (f g : RepeatedStates (Fin 3) n → Bool) :
    let U := repeatedWeight n μ
    let V := repeatedWeight n ν
    let A := ∑ a, if f a then U a else 0
    let B := ∑ b, if g b then V b else 0
    |∑ a, ∑ b, repeatedJumpKernel n J K a b*
        (if f a then 1 else 0)*(if g b then 1 else 0)| ≤
      5*E*(2*A*(1-A))^(9/17:ℝ)*Real.sqrt (2*B*(1-B)) := by
  let U := repeatedWeight n μ
  let V := repeatedWeight n ν
  let A := ∑ a, if f a then U a else 0
  let B := ∑ b, if g b then V b else 0
  let F (a) : ℝ := if f a then 1 else 0
  let G (b) : ℝ := if g b then 1 else 0
  have hU : ∀ a, 0 ≤ U a := repeated_weight_nonneg n μ
    (fun i a => (by norm_num : (0:ℝ) ≤ 1/4).trans (hμ i a))
  have hV : ∀ b, 0 ≤ V b := repeated_weight_nonneg n ν
    (fun i a => (by norm_num : (0:ℝ) ≤ 1/4).trans (hν i a))
  have hVm (i : Fin n) : ∑ a, ν i a = 1 := by
    simp only [← hcol i]
    rw [Finset.sum_comm]
    simp only [hrow,hmass]
  have hf : (∑ a, U a*|F a-A|^(17/9:ℝ)) ≤ 2*A*(1-A) :=
    centered_indicator_power U f (17/9) (by norm_num) hU (repeated_weight_mass n μ hmass)
  have hg : (∑ b, V b*|G b-B|^(2:ℝ)) ≤ 2*B*(1-B) :=
    centered_indicator_power V g 2 (by norm_num) hV (repeated_weight_mass n ν hVm)
  have hf₀ : 0 ≤ ∑ a, U a*|F a-A|^(17/9:ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hU a) (Real.rpow_nonneg (abs_nonneg _) _)
  have hf' := Real.rpow_le_rpow hf₀ hf (by norm_num : 0 ≤ (9/17:ℝ))
  have hg' : finiteMarginalL2 V (fun b => G b-B) ≤ Real.sqrt (2*B*(1-B)) := by
    apply Real.sqrt_le_sqrt
    change (∑ b, V b*(G b-B)^2) ≤ _
    have he (r : ℝ) : |r|^(2:ℝ) = r^2 := by
      rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast,sq_abs]
    simpa only [he] using hg
  have hh := triple_product_general_mixed_bound n J K μ ν E hE hJ hdiag hclose hrow hcol hmass
    hμ hν hKr hKc hKb (fun a => F a-A) (fun b => G b-B)
  have heq := repeated_jump_loss_of_constants n J K hKr hKc F G A B
  change |∑ a, ∑ b, repeatedJumpKernel n J K a b*F a*G b| ≤ _
  rw [← heq]
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hf' (by positivity))
    hg' (Real.sqrt_nonneg _) (by
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (hf₀.trans hf) _)))

end
end WindowMerge
