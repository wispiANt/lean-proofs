module

public import Joined.WindowMerge.OneSidedStartOperator
public import Joined.WindowMerge.StartTensor

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def normalizedJoint {A B : Type*} (μ : A → ℝ) (ν : B → ℝ) (J : A → B → ℝ) :
    A → B → ℝ :=
  fun a b => J a b/(Real.sqrt (μ a)*Real.sqrt (ν b))

def unweightTest {A : Type*} (μ f : A → ℝ) : A → ℝ :=
  fun a => f a/Real.sqrt (μ a)

theorem vector_weighted_test_energy {A : Type*} [Fintype A]
    (μ f : A → ℝ) (hμ : ∀ a, 0 < μ a) :
    finiteMarginalL2 μ (unweightTest μ f) = vectorL2 f := by
  unfold finiteMarginalL2 vectorL2 vectorEnergy
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [unweightTest,div_pow,Real.sq_sqrt (hμ a).le]
  field_simp [(hμ a).ne']

theorem normalized_joint_pairing {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (J : A → B → ℝ) (f : A → ℝ) (g : B → ℝ) :
    vectorDot (matrixAct (normalizedJoint μ ν J) g) f =
      ∑ a, ∑ b, J a b*unweightTest μ f a*unweightTest ν g b := by
  simp only [vectorDot,matrixAct,Finset.sum_mul,normalizedJoint,unweightTest,div_eq_mul_inv,mul_inv]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem normalized_joint_mean {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (J : A → B → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b) (hJ : ∀ a b, 0 ≤ J a b)
    (hrow : ∀ a, (∑ b, J a b) = μ a) (hcol : ∀ b, (∑ a, J a b) = ν b) :
    matrixPreservesMean (normalizedJoint μ ν J) (fun a => Real.sqrt (μ a))
      (fun b => Real.sqrt (ν b)) := by
  have hzcol (a : A) (b : B) (hb : ν b = 0) : J a b = 0 := by
    have h := Finset.single_le_sum (fun x _ => hJ x b) (Finset.mem_univ a)
    rw [hcol b,hb] at h
    exact le_antisymm h (hJ a b)
  have hzrow (a : A) (b : B) (ha : μ a = 0) : J a b = 0 := by
    have h := Finset.single_le_sum (fun x _ => hJ a x) (Finset.mem_univ b)
    rw [hrow a,ha] at h
    exact le_antisymm h (hJ a b)
  constructor
  · funext a
    by_cases ha : μ a = 0
    · simp [matrixAct,normalizedJoint,ha]
    · have hsqrt := Real.sqrt_pos.2 (lt_of_le_of_ne (hμ a) (Ne.symm ha))
      have he (b : B) :
          normalizedJoint μ ν J a b*Real.sqrt (ν b) = J a b*(Real.sqrt (μ a))⁻¹ := by
        by_cases hb : ν b = 0
        · simp [normalizedJoint,hzcol a b hb]
        · have ht := Real.sqrt_pos.2 (lt_of_le_of_ne (hν b) (Ne.symm hb))
          unfold normalizedJoint
          field_simp [hsqrt.ne',ht.ne']
      simp only [matrixAct,he,← Finset.sum_mul,hrow]
      calc
        _ = (Real.sqrt (μ a))^2*(Real.sqrt (μ a))⁻¹ := by rw [Real.sq_sqrt (hμ a)]
        _ = _ := by field_simp [hsqrt.ne']
  · intro g
    rw [normalized_joint_pairing]
    have hf (a : A) (b : B) :
        J a b*unweightTest μ (fun a => Real.sqrt (μ a)) a = J a b := by
      by_cases ha : μ a = 0
      · simp only [hzrow a b ha,zero_mul]
      · have hh := Real.sqrt_pos.2 (lt_of_le_of_ne (hμ a) (Ne.symm ha))
        simp [unweightTest,hh.ne']
    simp only [hf]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hcol,unweightTest,vectorDot]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : ν b = 0
    · simp [hb]
    · have hh := Real.sqrt_pos.2 (lt_of_le_of_ne (hν b) (Ne.symm hb))
      field_simp [hh.ne']
      nlinarith only [congrArg (fun x : ℝ => x*g b) (Real.sq_sqrt (hν b))]

theorem vector_dual_bound {A : Type*} [Fintype A] (g : A → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ f, |vectorDot g f| ≤ K*vectorL2 f) : vectorL2 g ≤ K := by
  have hgg : vectorDot g g = vectorEnergy g := by simp only [vectorDot,vectorEnergy,pow_two]
  have h₀ : 0 ≤ vectorL2 g := Real.sqrt_nonneg _
  have h₁ := h g
  rw [hgg,abs_of_nonneg (vector_energy_nonneg _),← vector_l2_sq] at h₁
  by_cases hh : vectorL2 g = 0
  · rwa [hh]
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h₁) (lt_of_le_of_ne h₀ (Ne.symm hh))

theorem joint_weighted_cauchy {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (J : A → B → ℝ)
    (hJ : ∀ a b, 0 ≤ J a b)
    (hrow : ∀ a, (∑ b, J a b) = μ a) (hcol : ∀ b, (∑ a, J a b) = ν b)
    (f : A → ℝ) (g : B → ℝ) :
    |∑ a, ∑ b, J a b*f a*g b| ≤ finiteMarginalL2 μ f*finiteMarginalL2 ν g := by
  let F (x : A × B) := Real.sqrt (J x.1 x.2)*|f x.1|
  let G (x : A × B) := Real.sqrt (J x.1 x.2)*|g x.2|
  have hFG (x : A × B) : F x*G x = J x.1 x.2*|f x.1| * |g x.2| := by
    dsimp only [F,G]
    linear_combination (|f x.1|) * (|g x.2|) * Real.sq_sqrt (hJ x.1 x.2)
  have hFS : (∑ x, (F x)^2) = ∑ a, μ a*(f a)^2 := by
    simp only [F,mul_pow,Real.sq_sqrt (hJ _ _),sq_abs,Fintype.sum_prod_type,← Finset.sum_mul,hrow]
  have hGS : (∑ x, (G x)^2) = ∑ b, ν b*(g b)^2 := by
    simp only [G,mul_pow,Real.sq_sqrt (hJ _ _),sq_abs,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hcol]
  rw [← Fintype.sum_prod_type (fun x : A × B => J x.1 x.2*f x.1*g x.2)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (hJ _ _),← hFG]
  simpa only [hFS,hGS,finiteMarginalL2] using
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ F G)

theorem vector_weighted_test_le {A : Type*} [Fintype A]
    (μ f : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) :
    finiteMarginalL2 μ (unweightTest μ f) ≤ vectorL2 f := by
  unfold finiteMarginalL2 vectorL2 vectorEnergy
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : μ a = 0
  · rw [h,zero_mul]
    exact sq_nonneg _
  · rw [unweightTest,div_pow,Real.sq_sqrt (hμ a)]
    field_simp
    exact le_rfl

theorem normalized_joint_contraction {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (J : A → B → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b)
    (hJ : ∀ a b, 0 ≤ J a b)
    (hrow : ∀ a, (∑ b, J a b) = μ a) (hcol : ∀ b, (∑ a, J a b) = ν b)
    (g : B → ℝ) :
    vectorL2 (matrixAct (normalizedJoint μ ν J) g) ≤ vectorL2 g := by
  apply vector_dual_bound _ _ (Real.sqrt_nonneg _)
  intro f
  change |vectorDot (matrixAct (normalizedJoint μ ν J) g) f| ≤ vectorL2 g*vectorL2 f
  rw [normalized_joint_pairing]
  have h := joint_weighted_cauchy μ ν J hJ hrow hcol (unweightTest μ f) (unweightTest ν g)
  refine h.trans ((mul_le_mul (vector_weighted_test_le μ f hμ)
    (vector_weighted_test_le ν g hν) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  change vectorL2 f*vectorL2 g = vectorL2 g*vectorL2 f
  exact mul_comm _ _

theorem unweight_test_mean {A : Type*} [Fintype A]
    (μ f : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) :
    (∑ a, μ a*unweightTest μ f a) = vectorDot f (fun a => Real.sqrt (μ a)) := by
  unfold vectorDot
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [unweightTest]
  by_cases h : μ a = 0
  · simp [h]
  · have hroot := Real.sqrt_pos.2 (lt_of_le_of_ne (hμ a) (Ne.symm h))
    rw [← mul_div_assoc]
    apply (div_eq_iff hroot.ne').2
    rw [mul_assoc,← sq,Real.sq_sqrt (hμ a)]
    ring

theorem normalized_joint_centered_bound {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (J : A → B → ℝ) (ρ : ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b) (hρ : 0 ≤ ρ)
    (h : ∀ f g, (∑ b, ν b*g b) = 0 →
      |∑ a, ∑ b, J a b*f a*g b| ≤ ρ*finiteMarginalL2 μ f*finiteMarginalL2 ν g)
    (g : B → ℝ) (hg : vectorDot g (fun b => Real.sqrt (ν b)) = 0) :
    vectorL2 (matrixAct (normalizedJoint μ ν J) g) ≤ ρ*vectorL2 g := by
  apply vector_dual_bound _ _ (mul_nonneg hρ (Real.sqrt_nonneg _))
  intro f
  change _ ≤ (ρ*vectorL2 g)*vectorL2 f
  rw [normalized_joint_pairing]
  have he := h (unweightTest μ f) (unweightTest ν g) (by rwa [unweight_test_mean ν g hν])
  refine he.trans ?_
  have hn₁ := vector_weighted_test_le μ f hμ
  have hn₂ := vector_weighted_test_le ν g hν
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hn₁ hρ) hn₂ (Real.sqrt_nonneg _)
    (mul_nonneg hρ (Real.sqrt_nonneg _))).trans_eq ?_
  ring

theorem normalized_joint_difference_bound {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (J K : A → B → ℝ) (E : ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b) (hE : 0 ≤ E)
    (h : ∀ f g,
      |∑ a, ∑ b, (J a b-K a b)*f a*g b| ≤ E*finiteMarginalL2 μ f*finiteMarginalL2 ν g)
    (g : B → ℝ) :
    vectorL2 (matrixAct (normalizedJoint μ ν J-normalizedJoint μ ν K) g) ≤ E*vectorL2 g := by
  have he : normalizedJoint μ ν J-normalizedJoint μ ν K =
      normalizedJoint μ ν (J-K) := by
    funext a b
    simp only [normalizedJoint,Pi.sub_apply,sub_div]
  rw [he]
  apply vector_dual_bound _ _ (mul_nonneg hE (Real.sqrt_nonneg _))
  intro f
  change _ ≤ (E*vectorL2 g)*vectorL2 f
  rw [normalized_joint_pairing]
  refine (h (unweightTest μ f) (unweightTest ν g)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (vector_weighted_test_le μ f hμ) hE)
    (vector_weighted_test_le ν g hν) (Real.sqrt_nonneg _)
    (mul_nonneg hE (Real.sqrt_nonneg _))).trans_eq ?_
  ring

end
end WindowMerge
