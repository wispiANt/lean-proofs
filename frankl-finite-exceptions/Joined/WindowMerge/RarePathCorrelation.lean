module

public import Mathlib.Tactic.FinCases
public import Joined.WindowMerge.NormalizedJoint

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def constantPathMarginal {A : Type*} : Fin 3 ⊕ A → ℝ
  | .inl _ => 1/3
  | .inr _ => 0

def distinctConstantPaths {A B : Type*} : (Fin 3 ⊕ A) → (Fin 3 ⊕ B) → ℝ
  | .inl a, .inl b => if a = b then 0 else 1/6
  | _, _ => 0

theorem distinct_constant_rows {A B : Type*} [Fintype B] (a : Fin 3 ⊕ A) :
    (∑ b : Fin 3 ⊕ B, distinctConstantPaths a b) = constantPathMarginal a := by
  rw [Fintype.sum_sum_type]
  rcases a with a | a
  · fin_cases a <;> norm_num [distinctConstantPaths,constantPathMarginal,Fin.sum_univ_three]
  · simp [distinctConstantPaths,constantPathMarginal]

theorem distinct_constant_cols {A B : Type*} [Fintype A] (b : Fin 3 ⊕ B) :
    (∑ a : Fin 3 ⊕ A, distinctConstantPaths a b) = constantPathMarginal b := by
  have h (a : Fin 3 ⊕ A) : distinctConstantPaths a b = distinctConstantPaths b a := by
    rcases a with a | a <;> rcases b with b | b <;> simp [distinctConstantPaths,eq_comm]
  simp only [h,distinct_constant_rows]

private theorem constant_path_mass {A : Type*} [Fintype A] :
    (∑ a : Fin 3 ⊕ A, constantPathMarginal a) = 1 := by
  rw [Fintype.sum_sum_type]
  norm_num [constantPathMarginal, Fin.sum_univ_three]

private theorem weighted_abs_first {A : Type*} [Fintype A] (w f : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a, w a*|f a|) ≤ Real.sqrt (∑ a, w a)*finiteMarginalL2 w f := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun a : A => Real.sqrt (w a)) (fun a => Real.sqrt (w a) * |f a|)
  have he (a : A) : Real.sqrt (w a)*(Real.sqrt (w a)*|f a|) = w a*|f a| := by
    rw [← mul_assoc,← sq,Real.sq_sqrt (hw a)]
  simpa only [he,Real.sq_sqrt (hw _),mul_pow,sq_abs,finiteMarginalL2] using h

private theorem finite_marginal_l2_mono {X : Type*} [Fintype X]
    (m M k : X → ℝ) (hm : ∀ x, m x ≤ M x) :
    finiteMarginalL2 m k ≤ finiteMarginalL2 M k :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hm x) (sq_nonneg _))

private theorem residual_mixed_bound {A B : Type*} [Fintype A] [Fintype B]
    (R : (Fin 3 ⊕ A) → (Fin 3 ⊕ B) → ℝ)
    (μ : Fin 3 ⊕ A → ℝ) (ν : Fin 3 ⊕ B → ℝ)
    (f : Fin 3 ⊕ A → ℝ) (g : Fin 3 ⊕ B → ℝ)
    (e : ℝ) (hR : ∀ a b, 0 ≤ R a b)
    (hr : ∀ a, (∑ b, R a b) ≤ μ a) (hc : ∀ b, (∑ a, R a b) ≤ ν b)
    (he : (∑ a, ∑ b, R a b) = e)
    (hrare : ∀ a b, R (.inr a) (.inr b) = 0)
    (hf : ∀ a : Fin 3, |f (.inl a)| ≤ 2*finiteMarginalL2 μ f)
    (hg : ∀ b : Fin 3, |g (.inl b)| ≤ 2*finiteMarginalL2 ν g) :
    |∑ a, ∑ b, R a b*f a*g b| ≤
      4*Real.sqrt e*finiteMarginalL2 μ f*finiteMarginalL2 ν g := by
  let F := finiteMarginalL2 μ f
  let G := finiteMarginalL2 ν g
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  let lm (a : Fin 3 ⊕ A) := ∑ b, R a b
  let rm (b : Fin 3 ⊕ B) := ∑ a, R a b
  have hl : (∑ a, lm a*|f a|) ≤ Real.sqrt e*F := by
    refine (weighted_abs_first lm f (fun a => Finset.sum_nonneg fun b _ => hR a b)).trans ?_
    change Real.sqrt (∑ a, ∑ b, R a b)*finiteMarginalL2 lm f ≤ _
    rw [he]
    exact mul_le_mul_of_nonneg_left (finite_marginal_l2_mono lm μ f hr) (Real.sqrt_nonneg _)
  have hh : (∑ b, rm b*|g b|) ≤ Real.sqrt e*G := by
    refine (weighted_abs_first rm g (fun b => Finset.sum_nonneg fun a _ => hR a b)).trans ?_
    change Real.sqrt (∑ b, ∑ a, R a b)*finiteMarginalL2 rm g ≤ _
    rw [Finset.sum_comm,he]
    exact mul_le_mul_of_nonneg_left (finite_marginal_l2_mono rm ν g hc) (Real.sqrt_nonneg _)
  have hpoint (a : Fin 3 ⊕ A) (b : Fin 3 ⊕ B) :
      |R a b*f a*g b| ≤ R a b*(2*F*|g b|+2*G*|f a|) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (hR a b)]
    rcases a with a | a
    · have hx := mul_le_mul_of_nonneg_right (hf a) (abs_nonneg (g b))
      nlinarith only [mul_le_mul_of_nonneg_left hx (hR (.inl a) b),
        mul_nonneg (hR (.inl a) b) (mul_nonneg (by positivity : 0 ≤ 2*G) (abs_nonneg (f (.inl a))))]
    · rcases b with b | b
      · have hx := mul_le_mul_of_nonneg_left (hg b) (abs_nonneg (f (.inr a)))
        nlinarith only [mul_le_mul_of_nonneg_left hx (hR (.inr a) (.inl b)),
          mul_nonneg (hR (.inr a) (.inl b))
            (mul_nonneg (by positivity : 0 ≤ 2*F) (abs_nonneg (g (.inl b))))]
      · simp only [hrare,zero_mul,le_refl]
  have hsum : (∑ a, ∑ b, R a b*(2*F*|g b|+2*G*|f a|)) =
      2*F*(∑ b, rm b*|g b|)+2*G*(∑ a, lm a*|f a|) := by
    simp_rw [mul_add,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul]
      dsimp only [rm]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul]
      dsimp only [lm]
      ring
  calc
    _ = |∑ x : (Fin 3 ⊕ A) × (Fin 3 ⊕ B), R x.1 x.2*f x.1*g x.2| := by rw [Fintype.sum_prod_type]
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : (Fin 3 ⊕ A) × (Fin 3 ⊕ B), R x.1 x.2*(2*F*|g x.2|+2*G*|f x.1|) :=
      Finset.sum_le_sum fun x _ => hpoint x.1 x.2
    _ = _ := by rw [Fintype.sum_prod_type,hsum]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
      (mul_le_mul_of_nonneg_left hl (by positivity))).trans_eq (by ring)

private theorem constant_joint_formula {A B : Type*} [Fintype A] [Fintype B]
    (f : Fin 3 ⊕ A → ℝ) (g : Fin 3 ⊕ B → ℝ) :
    (∑ a, ∑ b, distinctConstantPaths a b*f a*g b) =
      (1/6)*((∑ a : Fin 3, f (.inl a))*(∑ b : Fin 3, g (.inl b)) -
        ∑ a : Fin 3, f (.inl a)*g (.inl a)) := by
  classical
  simp_rw [Fintype.sum_sum_type]
  simp only [distinctConstantPaths,zero_mul,Finset.sum_const_zero,add_zero]
  simp only [ite_mul,zero_mul]
  have he (a b : Fin 3) : (if a = b then (0:ℝ) else 1/6*f (.inl a)*g (.inl b)) =
      (1/6)*f (.inl a)*g (.inl b) - (if b = a then (1/6)*f (.inl a)*g (.inl b) else 0) := by
    by_cases h : a = b <;> simp [h,eq_comm]
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  simp only [Fin.sum_univ_three]
  ring

private theorem weighted_core_control {A : Type*} [Fintype A]
    (μ : Fin 3 ⊕ A → ℝ) (f : Fin 3 ⊕ A → ℝ) (σ e : ℝ) (hσ : 0 ≤ σ)
    (hμ : ∀ a, σ*constantPathMarginal a ≤ μ a)
    (hmass : ∑ a, (μ a-σ*constantPathMarginal a) = e) (hf : ∑ a, μ a*f a = 0) :
    σ*(∑ a : Fin 3, (f (.inl a))^2) ≤ 3*(finiteMarginalL2 μ f)^2 ∧
      σ*|∑ a : Fin 3, f (.inl a)| ≤ 3*Real.sqrt e*finiteMarginalL2 μ f := by
  let r (a : Fin 3 ⊕ A) := μ a-σ*constantPathMarginal a
  have hr (a : Fin 3 ⊕ A) : 0 ≤ r a := sub_nonneg.mpr (hμ a)
  have hμ₀ (a : Fin 3 ⊕ A) : 0 ≤ μ a := (mul_nonneg hσ (by cases a <;> norm_num [constantPathMarginal])).trans (hμ a)
  have hsq : (finiteMarginalL2 μ f)^2 = ∑ a, μ a*(f a)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg (hμ₀ a) (sq_nonneg _))
  have hr_le (a : Fin 3 ⊕ A) : r a ≤ μ a := by
    dsimp only [r]
    exact sub_le_self _ (mul_nonneg hσ (by cases a <;> norm_num [constantPathMarginal]))
  constructor
  · rw [hsq,Fintype.sum_sum_type]
    have ha : (∑ a : Fin 3, (σ/3)*(f (.inl a))^2) ≤
        ∑ a : Fin 3, μ (.inl a)*(f (.inl a))^2 := by
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simpa only [constantPathMarginal,mul_one_div] using hμ (.inl a)
    rw [← Finset.mul_sum] at ha
    have hb : 0 ≤ ∑ a : A, μ (.inr a)*(f (.inr a))^2 :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hμ₀ _) (sq_nonneg _)
    linarith only [ha,hb]
  · have hsum : (∑ a, r a*f a) = -(σ/3)*(∑ a : Fin 3, f (.inl a)) := by
      simp only [r,sub_mul,Finset.sum_sub_distrib,hf,zero_sub]
      rw [Fintype.sum_sum_type]
      simp only [constantPathMarginal,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,mul_one_div,
        ← Finset.mul_sum,neg_mul]
    have hnorm : finiteMarginalL2 r f ≤ finiteMarginalL2 μ f :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hr_le a) (sq_nonneg _))
    have hm : |∑ a, r a*f a| ≤ Real.sqrt e*finiteMarginalL2 μ f := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_mul,abs_of_nonneg (hr _)]
      exact (weighted_abs_first r f hr).trans
        (by rw [hmass]; exact mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
    rw [hsum,abs_mul,abs_neg,abs_of_nonneg (div_nonneg hσ (by norm_num))] at hm
    linarith only [hm]

/-- A law with a dominant uniform distinct-letter part and a single
rare observation in each outcome has a uniform centered contraction.
The spaces of rare states can have arbitrary finite cardinality. -/
theorem rare_path_correlation {A B : Type*} [Fintype A] [Fintype B]
    (J : (Fin 3 ⊕ A) → (Fin 3 ⊕ B) → ℝ)
    (μ : Fin 3 ⊕ A → ℝ) (ν : Fin 3 ⊕ B → ℝ)
    (f : Fin 3 ⊕ A → ℝ) (g : Fin 3 ⊕ B → ℝ) (e : ℝ)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 1/4096)
    (hJ : ∀ a b, (1-e)*distinctConstantPaths a b ≤ J a b)
    (hrare : ∀ a b, J (.inr a) (.inr b) = 0)
    (hrow : ∀ a, (∑ b, J a b) = μ a) (hcol : ∀ b, (∑ a, J a b) = ν b)
    (hmass : ∑ a, μ a = 1) (hf : ∑ a, μ a*f a = 0) (hg : ∑ b, ν b*g b = 0) :
    |∑ a, ∑ b, J a b*f a*g b| ≤ (3/5)*finiteMarginalL2 μ f*finiteMarginalL2 ν g := by
  let σ := 1-e
  let P (a : Fin 3 ⊕ A) (b : Fin 3 ⊕ B) := distinctConstantPaths a b
  let R (a : Fin 3 ⊕ A) (b : Fin 3 ⊕ B) := J a b-σ*P a b
  let F := finiteMarginalL2 μ f
  let G := finiteMarginalL2 ν g
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hσ : 0 ≤ σ := by dsimp [σ]; linarith
  have hσ2 : 1/2 ≤ σ := by dsimp [σ]; linarith
  have hR (a : Fin 3 ⊕ A) (b : Fin 3 ⊕ B) : 0 ≤ R a b := sub_nonneg.mpr (hJ a b)
  have hr (a : Fin 3 ⊕ A) : (∑ b, R a b) = μ a-σ*constantPathMarginal a := by
    simp only [R,P,Finset.sum_sub_distrib,← Finset.mul_sum,hrow,distinct_constant_rows]
  have hc (b : Fin 3 ⊕ B) : (∑ a, R a b) = ν b-σ*constantPathMarginal b := by
    simp only [R,P,Finset.sum_sub_distrib,← Finset.mul_sum,hcol,distinct_constant_cols]
  have hμ (a : Fin 3 ⊕ A) : σ*constantPathMarginal a ≤ μ a :=
    sub_nonneg.mp ((hr a) ▸ Finset.sum_nonneg (fun b _ => hR a b))
  have hν (b : Fin 3 ⊕ B) : σ*constantPathMarginal b ≤ ν b :=
    sub_nonneg.mp ((hc b) ▸ Finset.sum_nonneg (fun a _ => hR a b))
  have hμ₀ (a : Fin 3 ⊕ A) : 0 ≤ μ a :=
    (mul_nonneg hσ (by cases a <;> norm_num [constantPathMarginal])).trans (hμ a)
  have hν₀ (b : Fin 3 ⊕ B) : 0 ≤ ν b :=
    (mul_nonneg hσ (by cases b <;> norm_num [constantPathMarginal])).trans (hν b)
  have hem : (∑ a, ∑ b, R a b) = e := by
    simp only [hr,Finset.sum_sub_distrib,← Finset.mul_sum,hmass,constant_path_mass,mul_one,σ]
    ring
  have hen : (∑ b, (ν b-σ*constantPathMarginal b)) = e := by
    rw [← Finset.sum_congr rfl (fun b _ => hc b),Finset.sum_comm,hem]
  have hμatom (a : Fin 3) : 1/4 ≤ μ (.inl a) := by
    have hh := hμ (.inl a)
    change σ*(1/3) ≤ _ at hh
    dsimp only [σ] at hh
    linarith only [hh,he₁]
  have hνatom (b : Fin 3) : 1/4 ≤ ν (.inl b) := by
    have hh := hν (.inl b)
    change σ*(1/3) ≤ _ at hh
    dsimp only [σ] at hh
    linarith only [hh,he₁]
  have hres := residual_mixed_bound R μ ν f g e hR
    (fun a => (hr a).trans_le (sub_le_self _ (mul_nonneg hσ (by cases a <;> norm_num [constantPathMarginal]))))
    (fun b => (hc b).trans_le (sub_le_self _ (mul_nonneg hσ (by cases b <;> norm_num [constantPathMarginal]))))
    hem (fun a b => by simp [R,P,distinctConstantPaths,hrare])
    (fun a => finite_marginal_atom_bound μ f hμ₀ _ (hμatom a))
    (fun b => finite_marginal_atom_bound ν g hν₀ _ (hνatom b))
  have hfm : (∑ a, (μ a-σ*constantPathMarginal a)) = e := by
    rw [← Finset.sum_congr rfl (fun a _ => hr a),hem]
  obtain ⟨hf₂,hf₁⟩ := weighted_core_control μ f σ e hσ hμ hfm hf
  obtain ⟨hg₂,hg₁⟩ := weighted_core_control ν g σ e hσ hν hen hg
  let X := |∑ a : Fin 3, f (.inl a)|
  let Y := |∑ b : Fin 3, g (.inl b)|
  have hXY : σ*(X*Y) ≤ 18*e*F*G := by
    have hprod := mul_le_mul hf₁ hg₁ (mul_nonneg hσ (abs_nonneg _))
      (show 0 ≤ 3*Real.sqrt e*F by positivity)
    change (σ*X)*(σ*Y) ≤ (3*Real.sqrt e*F)*(3*Real.sqrt e*G) at hprod
    have hmid := mul_le_mul_of_nonneg_right hσ2 (mul_nonneg hσ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) :
      0 ≤ σ*(X*Y))
    nlinarith only [hprod,hmid,congrArg (fun x : ℝ => x*F*G) (Real.sq_sqrt he₀)]
  have hpair : σ*|∑ a : Fin 3, f (.inl a)*g (.inl a)| ≤ 3*F*G := by
    let F₀ (a : Fin 3) := Real.sqrt σ*|f (.inl a)|
    let G₀ (a : Fin 3) := Real.sqrt σ*|g (.inl a)|
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ F₀ G₀
    have hf₀ : (∑ a, (F₀ a)^2) ≤ 3*F^2 := by
      simpa only [F₀,mul_pow,Real.sq_sqrt hσ,sq_abs,← Finset.mul_sum,F] using hf₂
    have hg₀ : (∑ a, (G₀ a)^2) ≤ 3*G^2 := by
      simpa only [G₀,mul_pow,Real.sq_sqrt hσ,sq_abs,← Finset.mul_sum,G] using hg₂
    have hp (a : Fin 3) : F₀ a*G₀ a = σ*|f (.inl a)*g (.inl a)| := by
      rw [abs_mul]
      dsimp only [F₀,G₀]
      linear_combination (|f (.inl a)|) * (|g (.inl a)|) * Real.sq_sqrt hσ
    calc
      _ ≤ σ*(∑ a : Fin 3, |f (.inl a)*g (.inl a)|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hσ
      _ = ∑ a, F₀ a*G₀ a := by simp only [hp,Finset.mul_sum]
      _ ≤ _ := h
      _ ≤ Real.sqrt (3*F^2)*Real.sqrt (3*G^2) :=
        mul_le_mul (Real.sqrt_le_sqrt hf₀) (Real.sqrt_le_sqrt hg₀) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (3:ℝ)),Real.sqrt_mul (by norm_num : 0 ≤ (3:ℝ)),
          Real.sqrt_sq hF,Real.sqrt_sq hG]
        linear_combination F*G*Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  have hbase : σ*|∑ a, ∑ b, P a b*f a*g b| ≤ (3*e+1/2)*F*G := by
    rw [show (∑ a, ∑ b, P a b*f a*g b) =
        (1/6)*((∑ a : Fin 3, f (.inl a))*(∑ b : Fin 3, g (.inl b)) -
          ∑ a : Fin 3, f (.inl a)*g (.inl a)) from constant_joint_formula f g,abs_mul]
    rw [abs_of_nonneg (by norm_num : 0 ≤ (1/6:ℝ))]
    have htriangle :
        |(∑ a : Fin 3, f (.inl a))*(∑ b : Fin 3, g (.inl b)) -
            ∑ a : Fin 3, f (.inl a)*g (.inl a)| ≤
          |(∑ a : Fin 3, f (.inl a))*(∑ b : Fin 3, g (.inl b))| +
            |∑ a : Fin 3, f (.inl a)*g (.inl a)| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le ((∑ a : Fin 3, f (.inl a))*(∑ b : Fin 3, g (.inl b)))
          (-(∑ a : Fin 3, f (.inl a)*g (.inl a)))
    rw [abs_mul] at htriangle
    change _ ≤ X*Y+_ at htriangle
    nlinarith only [mul_le_mul_of_nonneg_left htriangle hσ,hXY,hpair]
  have hdecomp : (∑ a, ∑ b, J a b*f a*g b) =
      σ*(∑ a, ∑ b, P a b*f a*g b)+(∑ a, ∑ b, R a b*f a*g b) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      dsimp only [R]
      ring
  have hroot : Real.sqrt e ≤ 1/64 := by
    have heq := Real.sq_sqrt he₀
    have hh : (Real.sqrt e)^2 ≤ (1/64:ℝ)^2 := by rw [heq]; norm_num; exact he₁
    exact le_of_sq_le_sq hh (by norm_num)
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hσ]
  refine (add_le_add hbase hres).trans ?_
  change (3*e+1/2)*F*G+4*Real.sqrt e*F*G ≤ (3/5)*F*G
  have hcst : 3*e+1/2+4*Real.sqrt e ≤ 3/5 := by linarith only [he₁,hroot]
  nlinarith only [mul_le_mul_of_nonneg_right hcst (mul_nonneg hF hG)]

end
end WindowMerge
