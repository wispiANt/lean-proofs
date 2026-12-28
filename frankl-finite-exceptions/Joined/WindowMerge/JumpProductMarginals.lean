module

public import Joined.WindowMerge.CenteredIndicatorPower
public import Joined.WindowMerge.WeightedJumpHolder

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem repeated_weight_mass {A : Type*} [Fintype A]
    (n : ℕ) (w : Fin n → A → ℝ) (hm : ∀ i, ∑ a, w i a = 1) :
    (∑ a, repeatedWeight n w a) = 1 := by
  induction n with
  | zero =>
    letI : Unique (RepeatedStates A 0) := inferInstanceAs (Unique (ULift Unit))
    simp only [repeated_weight_zero,Fintype.sum_unique]
  | succ n ih =>
    letI : Fintype (RepeatedStates A n × A) :=
      @instFintypeProd (RepeatedStates A n) A (repeatedStatesFintype n) _
    change (∑ a : RepeatedStates A n × A, repeatedWeight n (fun i => w i.castSucc) a.1*w (Fin.last n) a.2) = 1
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,hm,mul_one]
    exact ih _ fun i => hm i.castSucc

private theorem repeated_jump_row_zero {A B : Type*} [Fintype B]
    (n : ℕ) (J K : Fin n → A → B → ℝ) (h : ∀ i a, ∑ b, K i a b = 0)
    (a : RepeatedStates A n) :
    (∑ b, repeatedJumpKernel n J K a b) = 0 := by
  induction n with
  | zero =>
    change (∑ _ : RepeatedStates B 0, (0:ℝ)) = 0
    exact Finset.sum_const_zero
  | succ n ih =>
    letI : Fintype (RepeatedStates B n × B) :=
      @instFintypeProd (RepeatedStates B n) B (repeatedStatesFintype n) _
    let k := Fin.last n
    let J₀ (i : Fin n) := J i.castSucc
    let K₀ (i : Fin n) := K i.castSucc
    change (∑ b : RepeatedStates B n × B,
      (repeatedJumpKernel n J₀ K₀ a.1 b.1*J k a.2 b.2+
        repeatedMatrix n J₀ a.1 b.1*K k a.2 b.2)) = 0
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,h,mul_zero,add_zero,← Finset.sum_mul]
    rw [ih J₀ K₀ (fun i => h i.castSucc),zero_mul]

theorem repeated_jump_transpose {A B : Type*}
    (n : ℕ) (J K : Fin n → A → B → ℝ)
    (a : RepeatedStates A n) (b : RepeatedStates B n) :
    repeatedJumpKernel n J K a b =
      repeatedJumpKernel n (fun i b a => J i a b) (fun i b a => K i a b) b a := by
  have hmat (n : ℕ) (J : Fin n → A → B → ℝ)
      (a : RepeatedStates A n) (b : RepeatedStates B n) :
      repeatedMatrix n J a b = repeatedMatrix n (fun i b a => J i a b) b a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change repeatedMatrix n (fun i => J i.castSucc) a.1 b.1*J (Fin.last n) a.2 b.2 =
        repeatedMatrix n (fun i b a => J i.castSucc a b) b.1 a.1*J (Fin.last n) a.2 b.2
      rw [ih]
  induction n with
  | zero => rfl
  | succ n ih =>
    change repeatedJumpKernel n (fun i => J i.castSucc) (fun i => K i.castSucc) a.1 b.1*
      J (Fin.last n) a.2 b.2+repeatedMatrix n (fun i => J i.castSucc) a.1 b.1*K (Fin.last n) a.2 b.2 =
      repeatedJumpKernel n (fun i b a => J i.castSucc a b) (fun i b a => K i.castSucc a b) b.1 a.1*
        J (Fin.last n) a.2 b.2+repeatedMatrix n (fun i b a => J i.castSucc a b) b.1 a.1*K (Fin.last n) a.2 b.2
    rw [ih,hmat]

theorem repeated_jump_loss_of_constants {A B : Type*} [Fintype A] [Fintype B]
    (n : ℕ) (J K : Fin n → A → B → ℝ)
    (hrow : ∀ i a, ∑ b, K i a b = 0) (hcol : ∀ i b, ∑ a, K i a b = 0)
    (f : RepeatedStates A n → ℝ) (g : RepeatedStates B n → ℝ) (u v : ℝ) :
    (∑ a, ∑ b, repeatedJumpKernel n J K a b*(f a-u)*(g b-v)) =
      ∑ a, ∑ b, repeatedJumpKernel n J K a b*f a*g b := by
  let R := repeatedJumpKernel n J K
  have hr (a) : ∑ b, R a b = 0 := repeated_jump_row_zero n J K hrow a
  have hc (b) : ∑ a, R a b = 0 := by
    simp only [R,repeated_jump_transpose n J K]
    exact repeated_jump_row_zero n (fun i b a => J i a b) (fun i b a => K i a b) hcol b
  change (∑ a, ∑ b, R a b*(f a-u)*(g b-v)) = _
  have he (a b) :
      R a b*(f a-u)*(g b-v) = R a b*f a*g b-u*(R a b*g b)-v*((f a-u)*R a b) := by ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,hr,mul_zero,sub_zero]
  have hz : (∑ a, ∑ b, R a b*g b) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hc,zero_mul,Finset.sum_const_zero]
  rw [hz,mul_zero,sub_zero]

theorem triple_jump_zero_rows (v : Fin 3 → ℝ) (κ : ℝ) (a : Fin 3) :
    (∑ b, tripleJumpKernel v κ a b) = 0 := by
  have h := triple_jump_kernel_pairing v (fun i => if i=a then 1 else 0) (fun _ => 1) κ
  simpa only [mul_one,mul_ite,Finset.sum_ite_irrel,Finset.sum_const_zero,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_self,zero_div] using h

theorem triple_jump_zero_columns (v : Fin 3 → ℝ) (κ : ℝ) (b : Fin 3) :
    (∑ a, tripleJumpKernel v κ a b) = 0 := by
  have h := triple_jump_kernel_pairing v (fun _ => 1) (fun i => if i=b then 1 else 0) κ
  simpa only [mul_one,mul_ite,Finset.sum_const_zero,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_self,zero_div] using h

/-- The conditional asymmetric jump bound for two indicator tests.
Centering by the actual marginals costs no jump contribution. -/
theorem triple_indicator_mixed_jump
    (n : ℕ) (J : Fin n → Fin 3 → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
    (μ ν : Fin n → Fin 3 → ℝ) (κ τ : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hv : ∀ i a, |v i a| ≤ τ)
    (hJ : ∀ i a b, 0 ≤ J i a b) (hdiag : ∀ i a, J i a a = 0)
    (hclose : ∀ i a b, a ≠ b → |J i a b-1/6| ≤ 1/200)
    (hrow : ∀ i a, ∑ b, J i a b = μ i a) (hcol : ∀ i b, ∑ a, J i a b = ν i b)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (hμ : ∀ i a, 1/4 ≤ μ i a) (hν : ∀ i b, 1/4 ≤ ν i b)
    (f g : RepeatedStates (Fin 3) n → Bool) :
    let U := repeatedWeight n μ
    let V := repeatedWeight n ν
    let A := ∑ a, if f a then U a else 0
    let B := ∑ b, if g b then V b else 0
    |∑ a, ∑ b, repeatedJumpKernel n J (fun i => tripleJumpKernel (v i) κ) a b*
        (if f a then 1 else 0)*(if g b then 1 else 0)| ≤
      160*κ*τ*(2*A*(1-A))^(9/17:ℝ)*Real.sqrt (2*B*(1-B)) := by
  let U := repeatedWeight n μ
  let V := repeatedWeight n ν
  let A := ∑ a, if f a then U a else 0
  let B := ∑ b, if g b then V b else 0
  let F (a) : ℝ := if f a then 1 else 0
  let G (b) : ℝ := if g b then 1 else 0
  let K := fun i => tripleJumpKernel (v i) κ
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
  have hh := triple_product_jump_mixed_bound n J v μ ν κ τ hκ hτ hv hJ hdiag hclose hrow hcol hmass
    hμ hν (fun a => F a-A) (fun b => G b-B)
  have heq := repeated_jump_loss_of_constants n J K (fun i => triple_jump_zero_rows (v i) κ)
    (fun i => triple_jump_zero_columns (v i) κ) F G A B
  change |∑ a, ∑ b, repeatedJumpKernel n J K a b*F a*G b| ≤ _
  rw [← heq]
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hf' (by positivity))
    hg' (Real.sqrt_nonneg _) (by
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (hf₀.trans hf) _)))

end
end WindowMerge
