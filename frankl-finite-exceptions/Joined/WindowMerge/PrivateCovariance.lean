module

public import Joined.WindowMerge.MixedKernelAverage
public import Joined.WindowMerge.PathMixtureIntegral

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

theorem private_weight_sum (w : I → ℝ) (a : A → ℝ) (b : B → ℝ)
    (hw : ∑ i, w i = 1) (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1) :
    ∑ r : I × (A × B), w r.1*(a r.2.1*b r.2.2) = 1 := by
  simp only [Fintype.sum_prod_type,← Finset.mul_sum,hb,mul_one,ha,hw]

theorem private_first_sum (w : I → ℝ) (a : A → ℝ) (b : B → ℝ)
    (hb : ∑ i, b i = 1) (f : A → I → ℝ) :
    (∑ r : I × (A × B), w r.1*(a r.2.1*b r.2.2)*f r.2.1 r.1) =
      ∑ x, a x*∑ i, w i*f x i := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,← Finset.sum_mul,← Finset.mul_sum,hb,mul_one]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem private_second_sum (w : I → ℝ) (a : A → ℝ) (b : B → ℝ)
    (ha : ∑ i, a i = 1) (f : B → I → ℝ) :
    (∑ r : I × (A × B), w r.1*(a r.2.1*b r.2.2)*f r.2.2 r.1) =
      ∑ y, b y*∑ i, w i*f y i := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,← Finset.mul_sum,ha,one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem weighted_root (a p : A → ℝ) (ha : ∀ x, 0 ≤ a x) (ha₁ : ∑ x, a x = 1)
    (hp : ∀ x, p x ∈ Icc (0:ℝ) 1) :
    let P := ∑ x, a x*p x
    (∑ x, a x*Real.sqrt (p x*(1-p x))) ≤ Real.sqrt (P*(1-P)) := by
  intro P
  let f (x) := p x*(1-p x)
  have hf (x) : 0 ≤ f x := mul_nonneg (hp x).1 (sub_nonneg.mpr (hp x).2)
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun r => Real.sqrt (a r))
    (fun r => Real.sqrt (a r)*Real.sqrt (f r))
  refine le_trans ?_ (Real.sqrt_le_sqrt (weighted_bernoulli_spread_bound a p ha ha₁))
  change (∑ x, a x*Real.sqrt (f x)) ≤ Real.sqrt (∑ x, a x*f x)
  simpa only [mul_pow,← mul_assoc,← sq,Real.sq_sqrt (ha _),Real.sq_sqrt (hf _),
    ha₁,Real.sqrt_one,one_mul] using h

theorem private_covariance (a : A → ℝ) (b : B → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (ha₁ : ∑ x, a x = 1) (hb₁ : ∑ y, b y = 1)
    (p : A → ℝ) (q : B → ℝ) (J : A → B → ℝ) (ρ ε : ℝ)
    (hp : ∀ x, p x ∈ Icc (0:ℝ) 1) (hq : ∀ y, q y ∈ Icc (0:ℝ) 1) (hρ : 0 ≤ ρ)
    (h : ∀ x y, |J x y-p x*q y| ≤ ρ*Real.sqrt ((p x*(1-p x))*(q y*(1-q y)))+ε) :
    let P := ∑ x, a x*p x
    let Q := ∑ y, b y*q y
    |(∑ x, ∑ y, a x*b y*J x y)-P*Q| ≤ ρ*Real.sqrt ((P*(1-P))*(Q*(1-Q)))+ε := by
  intro P Q
  have hP : 0 ≤ P*(1-P) := by
    refine le_trans ?_ (weighted_bernoulli_spread_bound a p ha ha₁)
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ha x) (mul_nonneg (hp x).1 (sub_nonneg.mpr (hp x).2))
  have he : (∑ x, ∑ y, a x*b y*J x y)-P*Q = ∑ x, ∑ y, a x*b y*(J x y-p x*q y) := by
    unfold P Q
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [he,Real.sqrt_mul hP]
  let f (x) := Real.sqrt (p x*(1-p x))
  let g (y) := Real.sqrt (q y*(1-q y))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, ∑ y, (ρ*((a x*f x)*(b y*g y))+a x*b y*ε) := by
      apply Finset.sum_le_sum
      intro x _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul,abs_of_nonneg (mul_nonneg (ha x) (hb y))]
      refine (mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (ha x) (hb y))).trans_eq ?_
      rw [Real.sqrt_mul (mul_nonneg (hp x).1 (sub_nonneg.mpr (hp x).2))]
      unfold f g
      ring
    _ = ρ*((∑ x, a x*f x)*(∑ y, b y*g y))+ε := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,ha₁,hb₁,mul_one,one_mul]
    _ ≤ _ := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul
        (weighted_root a p ha ha₁ hp) (weighted_root b q hb hb₁ hq)
        (Finset.sum_nonneg fun y _ => mul_nonneg (hb y) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) hρ) le_rfl

theorem private_joint_sum (w : I → ℝ) (a : A → ℝ) (b : B → ℝ)
    (f : A → B → I → ℝ) :
    (∑ r : I × (A × B), w r.1*(a r.2.1*b r.2.2)*f r.2.1 r.2.2 r.1) =
      ∑ x, ∑ y, a x*b y*∑ i, w i*f x y i := by
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem private_indicator_range {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (w : I → ℝ) (ν : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (F : ∀ i, Ω i → ℝ) (hf : ∀ i x, F i x ∈ Icc (0:ℝ) 1) :
    ∑ i, w i*(∫ x, F i x ∂ν i) ∈ Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw _) (integral_nonneg fun x => (hf i x).1),?_⟩
  refine le_trans ?_ hw₁.le
  apply Finset.sum_le_sum
  intro i _
  refine mul_le_of_le_one_right (hw i) ?_
  simpa using integral_mono_of_nonneg (ae_of_all _ fun x => (hf i x).1)
    (integrable_const (μ := ν i) (1:ℝ)) (ae_of_all _ fun x => (hf i x).2)

theorem private_tail_bound (a : A → ℝ) (ha : ∀ x, 0 ≤ a x) (ha₁ : ∑ x, a x = 1)
    (f g : A → ℝ) (ε : ℝ) (h : ∀ x, |f x-g x| ≤ ε) :
    |(∑ x, a x*f x)-(∑ x, a x*g x)| ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, a x*ε := by
      apply Finset.sum_le_sum
      intro x _
      rw [← mul_sub,abs_mul,abs_of_nonneg (ha x)]
      exact mul_le_mul_of_nonneg_left (h x) (ha x)
    _ = ε := by rw [← Finset.sum_mul,ha₁,one_mul]
end WindowMerge
