module

public import Joined.WindowMerge.RarePathCorrelation
public import Joined.WindowMerge.StartTensorIterate

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

theorem rare_path_mixed_contraction {A B : Type*} [Fintype A] [Fintype B]
    (J : (Fin 3 ⊕ A) → (Fin 3 ⊕ B) → ℝ)
    (μ : Fin 3 ⊕ A → ℝ) (ν : Fin 3 ⊕ B → ℝ)
    (f : Fin 3 ⊕ A → ℝ) (g : Fin 3 ⊕ B → ℝ) (e : ℝ)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 1/4096)
    (hJ : ∀ a b, (1-e)*distinctConstantPaths a b ≤ J a b)
    (hrare : ∀ a b, J (.inr a) (.inr b) = 0)
    (hrow : ∀ a, (∑ b, J a b) = μ a) (hcol : ∀ b, (∑ a, J a b) = ν b)
    (hmass : ∑ a, μ a = 1) (hg : ∑ b, ν b*g b = 0) :
    |∑ a, ∑ b, J a b*f a*g b| ≤ (3/5)*finiteMarginalL2 μ f*finiteMarginalL2 ν g := by
  let c := ∑ a, μ a*f a
  let f₀ (a : Fin 3 ⊕ A) := f a-c
  have hf : (∑ a, μ a*f₀ a) = 0 := by
    simp only [f₀,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hmass,one_mul,sub_self,c]
  have hfnorm : finiteMarginalL2 μ f₀ ≤ finiteMarginalL2 μ f := by
    apply Real.sqrt_le_sqrt
    have h (a : Fin 3 ⊕ A) : μ a*(f₀ a)^2 =
        μ a*(f a)^2-2*c*(μ a*f a)+μ a*c^2 := by dsimp [f₀]; ring
    simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
      hmass,one_mul]
    change _-2*c*c+c^2 ≤ _
    nlinarith only [sq_nonneg c]
  have heq : (∑ a, ∑ b, J a b*f a*g b) = ∑ a, ∑ b, J a b*f₀ a*g b := by
    have h (a : Fin 3 ⊕ A) (b : Fin 3 ⊕ B) :
        J a b*f₀ a*g b = J a b*f a*g b - c*(J a b*g b) := by dsimp [f₀]; ring
    simp only [h,Finset.sum_sub_distrib,← Finset.mul_sum]
    have hzero : (∑ a, ∑ b, J a b*g b) = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,hcol,hg]
    rw [hzero,mul_zero,sub_zero]
  rw [heq]
  refine (rare_path_correlation J μ ν f₀ g e he₀ he₁ hJ hrare hrow hcol hmass hf hg).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfnorm (by norm_num)) (Real.sqrt_nonneg _)

/-- Product start replacement with a constant independent of the number
of triples. Each coordinate allows a separate score law and marginals. -/
theorem repeated_normalized_joint_start_bound {A B : Type*} [Fintype A] [Fintype B]
    (n : ℕ) (J K : Fin n → (Fin 3 ⊕ A) → (Fin 3 ⊕ B) → ℝ)
    (μ : Fin n → Fin 3 ⊕ A → ℝ) (ν : Fin n → Fin 3 ⊕ B → ℝ)
    (e E : ℝ) (he₀ : 0 ≤ e) (he₁ : e ≤ 1/4096) (hE : 0 ≤ E)
    (hJ : ∀ i a b, (1-e)*distinctConstantPaths a b ≤ J i a b)
    (hrare : ∀ i a b, J i (.inr a) (.inr b) = 0)
    (hK : ∀ i a b, 0 ≤ K i a b)
    (hrowJ : ∀ i a, (∑ b, J i a b) = μ i a) (hcolJ : ∀ i b, (∑ a, J i a b) = ν i b)
    (hrowK : ∀ i a, (∑ b, K i a b) = μ i a) (hcolK : ∀ i b, (∑ a, K i a b) = ν i b)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (hdiff : ∀ i f g, |∑ a, ∑ b, (J i a b-K i a b)*f a*g b| ≤
      E*finiteMarginalL2 (μ i) f*finiteMarginalL2 (ν i) g)
    (g : RepeatedStates (Fin 3 ⊕ B) n → ℝ) :
    let T := fun i => normalizedJoint (μ i) (ν i) (J i)
    let S := fun i => normalizedJoint (μ i) (ν i) (K i)
    vectorL2 (matrixAct (repeatedMatrix n T-repeatedMatrix n S) g) ≤ (5/2)*E*vectorL2 g := by
  let T := fun i => normalizedJoint (μ i) (ν i) (J i)
  let S := fun i => normalizedJoint (μ i) (ν i) (K i)
  have hμ (i : Fin n) (a : Fin 3 ⊕ A) : 0 ≤ μ i a :=
    (hrowK i a) ▸ Finset.sum_nonneg (fun b _ => hK i a b)
  have hν (i : Fin n) (b : Fin 3 ⊕ B) : 0 ≤ ν i b :=
    (hcolK i b) ▸ Finset.sum_nonneg (fun a _ => hK i a b)
  have hJ₀ (i : Fin n) (a : Fin 3 ⊕ A) (b : Fin 3 ⊕ B) : 0 ≤ J i a b := by
    refine (mul_nonneg (by linarith : 0 ≤ 1-e) ?_).trans (hJ i a b)
    rcases a with a | a <;> rcases b with b | b <;> simp [distinctConstantPaths]
    split <;> norm_num
  have hνmass (i : Fin n) : ∑ b, ν i b = 1 := by
    simp only [← hcolK i]
    rw [Finset.sum_comm]
    simp only [hrowK,hmass]
  have h := repeated_matrix_perturbation E (3/5) hE (by norm_num) (by norm_num) n T S
    (fun i a => Real.sqrt (μ i a)) (fun i b => Real.sqrt (ν i b))
    (fun i => by simp only [vectorEnergy,Real.sq_sqrt (hμ _ _),hmass])
    (fun i => by simp only [vectorEnergy,Real.sq_sqrt (hν _ _),hνmass])
    (fun i => normalized_joint_mean (μ i) (ν i) (J i) (hμ i) (hν i) (hJ₀ i) (hrowJ i) (hcolJ i))
    (fun i => normalized_joint_mean (μ i) (ν i) (K i) (hμ i) (hν i) (hK i) (hrowK i) (hcolK i))
    (fun i => normalized_joint_contraction (μ i) (ν i) (K i) (hμ i) (hν i) (hK i) (hrowK i) (hcolK i))
    (fun i => normalized_joint_centered_bound (μ i) (ν i) (J i) (3/5) (hμ i) (hν i) (by norm_num)
      (fun f g hg => rare_path_mixed_contraction (J i) (μ i) (ν i) f g e he₀ he₁ (hJ i)
        (hrare i) (hrowJ i) (hcolJ i) (hmass i) hg))
    (fun i => normalized_joint_difference_bound (μ i) (ν i) (J i) (K i) E (hμ i) (hν i) hE (hdiff i)) g
  change vectorL2 (matrixAct (repeatedMatrix n T-repeatedMatrix n S) g) ≤ _
  refine h.trans_eq ?_
  ring

end
end WindowMerge
