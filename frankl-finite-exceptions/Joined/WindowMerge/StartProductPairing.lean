module

public import Joined.WindowMerge.StartJointProduct

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def repeatedWeight {A : Type*} (n : ℕ) (μ : Fin n → A → ℝ) : RepeatedStates A n → ℝ :=
  Nat.rec (motive := fun k => (Fin k → A → ℝ) → RepeatedStates A k → ℝ) (fun _ _ => 1)
    (fun k smaller marginal a => smaller (fun i => marginal i.castSucc) a.1*marginal (Fin.last k) a.2) n μ

theorem repeated_weight_zero {A : Type*} (μ : Fin 0 → A → ℝ) :
    repeatedWeight 0 μ = fun _ => 1 := rfl

theorem repeated_weight_succ {A : Type*} (n : ℕ) (μ : Fin (n+1) → A → ℝ) :
    repeatedWeight (n+1) μ =
      fun a => repeatedWeight n (fun i => μ i.castSucc) a.1*μ (Fin.last n) a.2 := rfl

theorem repeated_weight_nonneg {A : Type*} (n : ℕ) (μ : Fin n → A → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (a : RepeatedStates A n) : 0 ≤ repeatedWeight n μ a := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (ih _ (fun i => hμ i.castSucc) a.1) (hμ _ _)

theorem repeated_normalized_joint {A B : Type*}
    (n : ℕ) (J : Fin n → A → B → ℝ) (μ : Fin n → A → ℝ) (ν : Fin n → B → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i b, 0 ≤ ν i b) :
    repeatedMatrix n (fun i => normalizedJoint (μ i) (ν i) (J i)) =
      normalizedJoint (repeatedWeight n μ) (repeatedWeight n ν) (repeatedMatrix n J) := by
  induction n with
  | zero =>
    funext a b
    simp [repeated_matrix_zero,repeated_weight_zero,normalizedJoint]
  | succ n ih =>
    funext a b
    change repeatedMatrix n (fun i => normalizedJoint (μ i.castSucc) (ν i.castSucc) (J i.castSucc))
        a.1 b.1 * normalizedJoint (μ (Fin.last n)) (ν (Fin.last n)) (J (Fin.last n)) a.2 b.2 = _
    rw [ih (fun i => J i.castSucc) (fun i => μ i.castSucc) (fun i => ν i.castSucc)
      (fun i => hμ i.castSucc) (fun i => hν i.castSucc)]
    simp only [normalizedJoint,repeated_weight_succ,repeated_matrix_succ,matrixTensor]
    rw [Real.sqrt_mul (repeated_weight_nonneg n (fun i => μ i.castSucc) (fun i => hμ i.castSucc) a.1),
      Real.sqrt_mul (repeated_weight_nonneg n (fun i => ν i.castSucc) (fun i => hν i.castSucc) b.1)]
    simp only [div_eq_mul_inv,mul_inv]
    ring

theorem repeated_joint_zero {A B : Type*} (n : ℕ) (J : Fin n → A → B → ℝ)
    (μ : Fin n → A → ℝ) (ν : Fin n → B → ℝ)
    (hz : ∀ i a b, μ i a = 0 ∨ ν i b = 0 → J i a b = 0)
    (a : RepeatedStates A n) (b : RepeatedStates B n)
    (h : repeatedWeight n μ a = 0 ∨ repeatedWeight n ν b = 0) :
    repeatedMatrix n J a b = 0 := by
  induction n with
  | zero => simp [repeated_weight_zero] at h
  | succ n ih =>
    change repeatedMatrix n (fun i => J i.castSucc) a.1 b.1 * J (Fin.last n) a.2 b.2 = 0
    simp only [repeated_weight_succ,mul_eq_zero] at h
    rcases h with (ha | ha) | (hb | hb)
    · rw [ih _ _ _ (fun i => hz i.castSucc) a.1 b.1 (.inl ha),zero_mul]
    · rw [hz _ _ _ (.inl ha),mul_zero]
    · rw [ih _ _ _ (fun i => hz i.castSucc) a.1 b.1 (.inr hb),zero_mul]
    · rw [hz _ _ _ (.inr hb),mul_zero]

def weightTest {A : Type*} (μ f : A → ℝ) : A → ℝ :=
  fun a => Real.sqrt (μ a)*f a

theorem vector_weight_test {A : Type*} [Fintype A] (μ f : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) :
    vectorL2 (weightTest μ f) = finiteMarginalL2 μ f := by
  simp only [vectorL2,vectorEnergy,weightTest,mul_pow,Real.sq_sqrt (hμ _),finiteMarginalL2]

theorem weighted_joint_pairing {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (J : A → B → ℝ) (f : A → ℝ) (g : B → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b)
    (hz : ∀ a b, μ a = 0 ∨ ν b = 0 → J a b = 0) :
    vectorDot (matrixAct (normalizedJoint μ ν J) (weightTest ν g)) (weightTest μ f) =
      ∑ a, ∑ b, J a b*f a*g b := by
  rw [normalized_joint_pairing]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : μ a = 0
  · simp [hz a b (.inl ha)]
  · by_cases hb : ν b = 0
    · simp [hz a b (.inr hb)]
    · have h₁ := Real.sqrt_pos.2 (lt_of_le_of_ne (hμ a) (Ne.symm ha))
      have h₂ := Real.sqrt_pos.2 (lt_of_le_of_ne (hν b) (Ne.symm hb))
      simp only [unweightTest,weightTest,mul_comm (Real.sqrt (μ a)) (f a),mul_comm (Real.sqrt (ν b)) (g b),
        mul_div_cancel_right₀ _ h₁.ne',mul_div_cancel_right₀ _ h₂.ne']

theorem vector_dot_abs_le {A : Type*} [Fintype A] (f g : A → ℝ) :
    |vectorDot f g| ≤ vectorL2 f*vectorL2 g := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  simpa only [sq_abs,vectorL2,vectorEnergy] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => |f a|) (fun a => |g a|)

theorem repeated_joint_start_mixed_bound {A B : Type*} [Fintype A] [Fintype B]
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
    (f : RepeatedStates (Fin 3 ⊕ A) n → ℝ) (g : RepeatedStates (Fin 3 ⊕ B) n → ℝ) :
    |∑ a, ∑ b, (repeatedMatrix n J a b-repeatedMatrix n K a b)*f a*g b| ≤
      (5/2)*E*finiteMarginalL2 (repeatedWeight n μ) f*finiteMarginalL2 (repeatedWeight n ν) g := by
  let M := repeatedWeight n μ
  let N := repeatedWeight n ν
  have hμ (i a) : 0 ≤ μ i a := (hrowK i a) ▸ Finset.sum_nonneg (fun b _ => hK i a b)
  have hν (i b) : 0 ≤ ν i b := (hcolK i b) ▸ Finset.sum_nonneg (fun a _ => hK i a b)
  have hJ₀ (i a b) : 0 ≤ J i a b := by
    refine (mul_nonneg (by linarith : 0 ≤ 1-e) ?_).trans (hJ i a b)
    rcases a with a | a <;> rcases b with b | b <;> simp [distinctConstantPaths]
    split <;> norm_num
  have hZ (L : Fin n → (Fin 3 ⊕ A) → (Fin 3 ⊕ B) → ℝ)
      (hL : ∀ i a b, 0 ≤ L i a b) (hrow : ∀ i a, (∑ b, L i a b) = μ i a)
      (hcol : ∀ i b, (∑ a, L i a b) = ν i b) (i a b) :
      μ i a = 0 ∨ ν i b = 0 → L i a b = 0 := by
    intro hz
    apply le_antisymm _ (hL i a b)
    rcases hz with ha | hb
    · have h := Finset.single_le_sum (fun b _ => hL i a b) (Finset.mem_univ b)
      rw [hrow i a,ha] at h
      exact h
    · have h := Finset.single_le_sum (fun a _ => hL i a b) (Finset.mem_univ a)
      rw [hcol i b,hb] at h
      exact h
  have hz (a b) (h : M a = 0 ∨ N b = 0) :
      (repeatedMatrix n J-repeatedMatrix n K) a b = 0 := by
    simp only [Pi.sub_apply,repeated_joint_zero n J μ ν (hZ J hJ₀ hrowJ hcolJ) a b h,
      repeated_joint_zero n K μ ν (hZ K hK hrowK hcolK) a b h,sub_self]
  have hM := repeated_weight_nonneg n μ hμ
  have hN := repeated_weight_nonneg n ν hν
  have hsplit : normalizedJoint M N (repeatedMatrix n J-repeatedMatrix n K) =
      normalizedJoint M N (repeatedMatrix n J)-normalizedJoint M N (repeatedMatrix n K) := by
    funext a b
    simp only [normalizedJoint,Pi.sub_apply,sub_div]
  have hf := vector_weight_test M f hM
  have hg := vector_weight_test N g hN
  have h := repeated_normalized_joint_start_bound n J K μ ν e E he₀ he₁ hE hJ hrare hK
    hrowJ hcolJ hrowK hcolK hmass hdiff (weightTest N g)
  change |∑ a, ∑ b, (repeatedMatrix n J-repeatedMatrix n K) a b*f a*g b| ≤ (5/2)*E*finiteMarginalL2 M f*finiteMarginalL2 N g
  rw [← weighted_joint_pairing M N _ f g hM hN hz,hsplit]
  rw [← repeated_normalized_joint n J μ ν hμ hν,← repeated_normalized_joint n K μ ν hμ hν]
  refine (vector_dot_abs_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq ?_
  change (5/2)*E*vectorL2 (weightTest N g)*vectorL2 (weightTest M f) = _
  rw [hf,hg]
  ring

end
end WindowMerge
