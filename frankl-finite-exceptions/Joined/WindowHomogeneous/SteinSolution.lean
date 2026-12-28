module

public import Joined.WindowHomogeneous.Mills
public import Joined.WindowHomogeneous.Parity
public import Joined.WindowHomogeneous.Step

@[expose] public section

/-! An explicit solution of Stein's equation for the step functions of 16.1. Here
`c = √(2π)`, `u = e^{x²/2}`, and `(g,G)` is a symmetric smooth step at scale `κ`.

The even function `h = ev p`, `p = c·u·(x-G)+(c/2)·mills`, satisfies
`h'-xh = od(c·u·(1-g)-c/2) = (H-g)c·u-c(H-1/2)`, and `F = p'+xp+q` satisfies
`F'-xF = p''+1/3-(x²-1)c·u·(x-G)`, so that `Eh'' = -1/3+O(κ)`. -/

namespace WindowHomogeneous

open Real Set

/-- `u = e^{x²/2}`. -/
noncomputable def cobell (x : ℝ) : ℝ := exp (x^2/2)

theorem cobell_deriv (x : ℝ) : HasDerivAt cobell (x*cobell x) x := by
  refine (((hasDerivAt_pow 2 x).div_const 2).exp).congr_deriv ?_
  simp [cobell]; ring

theorem cobell_continuous : Continuous cobell := by unfold cobell; fun_prop

/-- A symmetric smooth step at scale `κ`. -/
structure SymStep (g G g' g'' : ℝ → ℝ) (κ : ℝ) : Prop where
  dG : ∀ x, HasDerivAt G (g x) x
  dg : ∀ x, HasDerivAt g (g' x) x
  dg' : ∀ x, HasDerivAt g' (g'' x) x
  cont : Continuous g''
  lip : ∃ B, ∀ x y, |g'' x-g'' y| ≤ B*|x-y|
  mem : ∀ x, 0 ≤ g x ∧ g x ≤ 1
  symm : ∀ x, g (-x) = 1-g x
  pos : 0 < κ
  le : κ ≤ 1
  right : ∀ x, κ ≤ x → G x = x ∧ g x = 1 ∧ g' x = 0 ∧ g'' x = 0

section
variable (g G g' g'' : ℝ → ℝ)

noncomputable def stP (x : ℝ) : ℝ := rootTau*cobell x*(x-G x)+rootTau/2*mills x
noncomputable def stP₁ (x : ℝ) : ℝ := x*stP G x+rootTau*cobell x*(1-g x)-rootTau/2
noncomputable def stP₂ (x : ℝ) : ℝ :=
  stP G x+x*stP₁ g G x+rootTau*cobell x*(x*(1-g x)-g' x)
noncomputable def stP₃ (x : ℝ) : ℝ := 2*stP₁ g G x+x*stP₂ g G g' x+
  rootTau*cobell x*(x*(x*(1-g x)-g' x)+(1-g x)-x*g' x-g'' x)
noncomputable def stQ (x : ℝ) : ℝ := rootTau/6*((x^3-3*x)*mills x-(x^2-1))-mills x/3
noncomputable def stQ₁ (x : ℝ) : ℝ := x*stQ x+rootTau/2*((x^2-1)*mills x)+1/3
noncomputable def stQ₂ (x : ℝ) : ℝ := stQ x+x*stQ₁ x+
  rootTau/2*(2*x*mills x+(x^2-1)*(x*mills x-1))
noncomputable def stF (x : ℝ) : ℝ := stP₁ g G x+x*stP G x+stQ x
noncomputable def stF₁ (x : ℝ) : ℝ := stP₂ g G g' x+(stP G x+x*stP₁ g G x)+stQ₁ x
noncomputable def stF₂ (x : ℝ) : ℝ :=
  stP₃ g G g' g'' x+(2*stP₁ g G x+x*stP₂ g G g' x)+stQ₂ x
end

variable {g G g' g'' : ℝ → ℝ} {κ : ℝ}

theorem SymStep.half (h : SymStep g G g' g'' κ) : g 0 = 1/2 := by
  have := h.symm 0; rw [neg_zero] at this; linarith

theorem SymStep.dP (h : SymStep g G g' g'' κ) (x : ℝ) : HasDerivAt (stP G) (stP₁ g G x) x := by
  have h₁ := (((cobell_deriv x).const_mul rootTau).mul ((hasDerivAt_id x).sub (h.dG x))).add
    ((mills_deriv x).const_mul (rootTau/2))
  refine h₁.congr_deriv ?_
  unfold stP₁ stP; simp only [Pi.sub_apply,id]; ring

theorem SymStep.dP₁ (h : SymStep g G g' g'' κ) (x : ℝ) :
    HasDerivAt (stP₁ g G) (stP₂ g G g' x) x := by
  have h₁ := (((hasDerivAt_id x).mul (h.dP x)).add
    (((cobell_deriv x).const_mul rootTau).mul ((h.dg x).const_sub 1))).sub_const (rootTau/2)
  refine h₁.congr_deriv ?_
  unfold stP₂; simp only [id]; ring

theorem SymStep.dP₂ (h : SymStep g G g' g'' κ) (x : ℝ) :
    HasDerivAt (stP₂ g G g') (stP₃ g G g' g'' x) x := by
  have h₁ := ((h.dP x).add ((hasDerivAt_id x).mul (h.dP₁ x))).add
    (((cobell_deriv x).const_mul rootTau).mul
      (((hasDerivAt_id x).mul ((h.dg x).const_sub 1)).sub (h.dg' x)))
  refine h₁.congr_deriv ?_
  unfold stP₃; simp only [Pi.sub_apply,Pi.mul_apply,id]; ring

theorem stQ_deriv (x : ℝ) : HasDerivAt stQ (stQ₁ x) x := by
  have h₁ := (((((hasDerivAt_pow 3 x).sub ((hasDerivAt_id x).const_mul 3)).mul
    (mills_deriv x)).sub ((hasDerivAt_pow 2 x).sub_const 1)).const_mul (rootTau/6)).sub
    ((mills_deriv x).div_const 3)
  refine h₁.congr_deriv ?_
  unfold stQ₁ stQ; simp; ring

theorem stQ₁_deriv (x : ℝ) : HasDerivAt stQ₁ (stQ₂ x) x := by
  have h₁ := (((hasDerivAt_id x).mul (stQ_deriv x)).add ((((hasDerivAt_pow 2 x).sub_const 1).mul
    (mills_deriv x)).const_mul (rootTau/2))).add_const (1/3)
  refine h₁.congr_deriv ?_
  unfold stQ₂; simp

theorem SymStep.dF (h : SymStep g G g' g'' κ) (x : ℝ) :
    HasDerivAt (stF g G) (stF₁ g G g' x) x := by
  refine (((h.dP₁ x).add ((hasDerivAt_id x).mul (h.dP x))).add (stQ_deriv x)).congr_deriv ?_
  unfold stF₁; simp

theorem SymStep.dF₁ (h : SymStep g G g' g'' κ) (x : ℝ) :
    HasDerivAt (stF₁ g G g') (stF₂ g G g' g'' x) x := by
  refine (((h.dP₂ x).add ((h.dP x).add ((hasDerivAt_id x).mul (h.dP₁ x)))).add
    (stQ₁_deriv x)).congr_deriv ?_
  unfold stF₂; simp; ring

theorem SymStep.P₁_zero (h : SymStep g G g' g'' κ) : stP₁ g G 0 = 0 := by
  unfold stP₁ cobell; rw [h.half]; simp; ring

theorem SymStep.F_zero (h : SymStep g G g' g'' κ) : stF g G 0 = 0 := by
  unfold stF stQ; rw [h.P₁_zero,mills_zero]; ring

theorem stF_stein (x : ℝ) : stF₁ g G g' x-x*stF g G x =
    stP₂ g G g' x+1/3-(x^2-1)*(rootTau*cobell x*(x-G x)) := by
  unfold stF₁ stF stQ₁ stP; ring

theorem bounded_half {f : ℝ → ℝ} (hc : Continuous f) {C : ℝ} (h : ∀ x, 1 ≤ x → |f x| ≤ C) :
    ∃ B, 0 ≤ B ∧ ∀ x, 0 ≤ x → |f x| ≤ B := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨max C D,((abs_nonneg _).trans (h 1 le_rfl)).trans (le_max_left _ _),fun x hx => ?_⟩
  by_cases h₁ : 1 ≤ x
  · exact (h x h₁).trans (le_max_left _ _)
  · exact (hD x ⟨hx,by linarith⟩).trans (le_max_right _ _)

theorem mills_facts {x : ℝ} (hx : 1 ≤ x) : 0 ≤ mills x ∧ mills x ≤ 1 ∧ 0 ≤ x*mills x ∧
    x*mills x ≤ 1 ∧ 0 ≤ (1+x^2)*mills x-x ∧ x*((1+x^2)*mills x-x) ≤ 1 ∧
    -2 ≤ x^2*((x^3+3*x)*mills x-x^2-2) ∧ (x^3+3*x)*mills x-x^2-2 ≤ 0 := by
  have hx₀ : 0 < x := by linarith
  have h₁ := mills_le_one hx₀
  have h₂ := le_mills hx₀
  have h₃ := mills_le hx₀
  have h₀ := mills_nonneg hx₀
  refine ⟨h₀,by nlinarith,by positivity,h₁,by linarith,?_,?_,by linarith⟩
  · nlinarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+x^2)]
  · have h₄ : -2 ≤ (1+x^2)*((x^3+3*x)*mills x-x^2-2) := by
      nlinarith [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ x^3+3*x)]
    nlinarith

/-- Uniform bounds for `p`, `F` and their derivatives. -/
theorem SymStep.bounds (h : SymStep g G g' g'' κ) : ∃ B, 1 ≤ B ∧ ∀ x, 0 ≤ x →
    |stP G x| ≤ B ∧ |stP₁ g G x| ≤ B ∧ |stP₂ g G g' x| ≤ B ∧ |stP₃ g G g' g'' x| ≤ B ∧
      |stF₁ g G g' x| ≤ B ∧ |stF₂ g G g' g'' x| ≤ B := by
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun x => (h.dG x).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (h.dg x).continuousAt
  have cg' : Continuous g' := continuous_iff_continuousAt.mpr fun x => (h.dg' x).continuousAt
  have cg'' := h.cont
  have cu := cobell_continuous
  have cm := mills_continuous
  have c₀ : Continuous (stP G) := by unfold stP; fun_prop
  have c₁ : Continuous (stP₁ g G) := by unfold stP₁; fun_prop
  have c₂ : Continuous (stP₂ g G g') := by unfold stP₂; fun_prop
  have c₃ : Continuous (stP₃ g G g' g'') := by unfold stP₃; fun_prop
  have q₀ : Continuous stQ := by unfold stQ; fun_prop
  have q₁ : Continuous stQ₁ := by unfold stQ₁; fun_prop
  have q₂ : Continuous stQ₂ := by unfold stQ₂; fun_prop
  have f₁ : Continuous (stF₁ g G g') := by unfold stF₁; fun_prop
  have f₂ : Continuous (stF₂ g G g' g'') := by unfold stF₂; fun_prop
  have hr := rootTau_pos
  have far (x : ℝ) (hx : 1 ≤ x) := h.right x (h.le.trans hx)
  have v₀ (x : ℝ) (hx : 1 ≤ x) : stP G x = rootTau/2*mills x := by
    unfold stP; rw [(far x hx).1]; ring
  have v₁ (x : ℝ) (hx : 1 ≤ x) : stP₁ g G x = rootTau/2*(x*mills x-1) := by
    unfold stP₁; rw [v₀ x hx,(far x hx).2.1]; ring
  have v₂ (x : ℝ) (hx : 1 ≤ x) : stP₂ g G g' x = rootTau/2*((1+x^2)*mills x-x) := by
    unfold stP₂; rw [v₀ x hx,v₁ x hx,(far x hx).2.1,(far x hx).2.2.1]; ring
  have v₃ (x : ℝ) (hx : 1 ≤ x) : stP₃ g G g' g'' x =
      rootTau/2*((x^3+3*x)*mills x-x^2-2) := by
    unfold stP₃; rw [v₁ x hx,v₂ x hx,(far x hx).2.1,(far x hx).2.2.1,(far x hx).2.2.2]; ring
  have w₁ (x : ℝ) (hx : 1 ≤ x) : stF₁ g G g' x = rootTau/6*(x*((x^3+3*x)*mills x-x^2-2)+
      3*((1+x^2)*mills x-x))-(x*mills x-1)/3 := by
    unfold stF₁ stQ₁ stQ; rw [v₀ x hx,v₁ x hx,v₂ x hx]; ring
  have w₂ (x : ℝ) (hx : 1 ≤ x) : stF₂ g G g' g'' x = rootTau/6*(4*((x^3+3*x)*mills x-x^2-2)+
      (x^2*((x^3+3*x)*mills x-x^2-2)+3*(x*((1+x^2)*mills x-x))))-((1+x^2)*mills x-x)/3 := by
    unfold stF₂ stQ₂ stQ₁ stQ; rw [v₁ x hx,v₂ x hx,v₃ x hx]; ring
  have M (x : ℝ) (hx : 1 ≤ x) := mills_facts hx
  have A₁ (x : ℝ) (hx : 1 ≤ x) : |(1+x^2)*mills x-x| ≤ 1 := by
    obtain ⟨-,-,-,-,h₅,h₆,-,-⟩ := M x hx
    rw [abs_of_nonneg h₅]; nlinarith
  have A₂ (x : ℝ) (hx : 1 ≤ x) : |(x^3+3*x)*mills x-x^2-2| ≤ 2 ∧
      |x*((x^3+3*x)*mills x-x^2-2)| ≤ 2 ∧ |x^2*((x^3+3*x)*mills x-x^2-2)| ≤ 2 := by
    obtain ⟨-,-,-,-,-,-,h₇,h₈⟩ := M x hx
    set A := (x^3+3*x)*mills x-x^2-2
    have a₀ : 0 ≤ -A := by linarith
    have a₁ : -A ≤ x*-A := le_mul_of_one_le_left a₀ hx
    have a₂ : x*-A ≤ x^2*-A := by nlinarith [mul_nonneg (by linarith : 0 ≤ x) a₀]
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
      abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have A₃ (x : ℝ) (hx : 1 ≤ x) : |mills x| ≤ 1 ∧ |x*mills x-1| ≤ 1 ∧
      |x*((1+x^2)*mills x-x)| ≤ 1 := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,-,-⟩ := M x hx
    exact ⟨abs_le.mpr ⟨by linarith,h₂⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
      abs_le.mpr ⟨by nlinarith,h₆⟩⟩
  have mulb {a b C : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ C) : |a*b| ≤ a*C := by
    rw [abs_mul,abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hb ha
  obtain ⟨B₀,p₀,b₀⟩ := bounded_half c₀ (C := rootTau/2*1) fun x hx => by
    rw [v₀ x hx]; exact mulb (by positivity) (A₃ x hx).1
  obtain ⟨B₁,p₁,b₁⟩ := bounded_half c₁ (C := rootTau/2*1) fun x hx => by
    rw [v₁ x hx]; exact mulb (by positivity) (A₃ x hx).2.1
  obtain ⟨B₂,p₂,b₂⟩ := bounded_half c₂ (C := rootTau/2*1) fun x hx => by
    rw [v₂ x hx]; exact mulb (by positivity) (A₁ x hx)
  obtain ⟨B₃,p₃,b₃⟩ := bounded_half c₃ (C := rootTau/2*2) fun x hx => by
    rw [v₃ x hx]; exact mulb (by positivity) (A₂ x hx).1
  obtain ⟨B₄,p₄,b₄⟩ := bounded_half f₁ (C := rootTau/6*5+1) fun x hx => by
    have e₁ := abs_le.mp (A₂ x hx).2.1; have e₂ := abs_le.mp (A₁ x hx)
    have e₃ := abs_le.mp (A₃ x hx).2.1
    rw [w₁ x hx]
    refine (abs_sub _ _).trans (add_le_add (mulb (by positivity) ?_) ?_)
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨B₅,p₅,b₅⟩ := bounded_half f₂ (C := rootTau/6*13+1) fun x hx => by
    have e₁ := abs_le.mp (A₂ x hx).1; have e₂ := abs_le.mp (A₁ x hx)
    have e₃ := abs_le.mp (A₃ x hx).2.2; have e₄ := abs_le.mp (A₂ x hx).2.2
    rw [w₂ x hx]
    refine (abs_sub _ _).trans (add_le_add (mulb (by positivity) ?_) ?_)
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨1+B₀+B₁+B₂+B₃+B₄+B₅,by linarith,fun x hx => ?_⟩
  have := b₀ x hx; have := b₁ x hx; have := b₂ x hx; have := b₃ x hx
  have := b₄ x hx; have := b₅ x hx
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- `0 ≤ x-G ≤ κ` on the half line. -/
theorem SymStep.gap (h : SymStep g G g' g'' κ) {x : ℝ} (hx : 0 ≤ x) :
    |x-G x| ≤ κ ∧ (κ ≤ x → x-G x = 0) := by
  have hr : κ ≤ x → x-G x = 0 := fun hk => by rw [(h.right x hk).1,sub_self]
  refine ⟨?_,hr⟩
  by_cases hk : κ ≤ x
  · rw [hr hk,abs_zero]; exact h.pos.le
  · have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := 1)
      (f := fun x => x-G x) (f' := fun x => 1-g x)
      (fun z _ => ((hasDerivAt_id z).sub (h.dG z)).hasDerivWithinAt)
      (fun z _ => by
        have := h.mem z
        rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]; linarith)
      (mem_univ κ) (mem_univ x)
    rw [hr' h,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [abs_of_nonpos (by linarith)]; linarith
where hr' (h : SymStep g G g' g'' κ) : κ-G κ = 0 := by rw [(h.right κ le_rfl).1,sub_self]

end WindowHomogeneous
