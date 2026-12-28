module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Joined.WindowHomogeneous.SteinSolution

@[expose] public section

/-! A symmetric smooth step exists at every scale. -/

namespace WindowHomogeneous

open Real Set MeasureTheory

theorem transition_symm (x : ℝ) : smoothTransition (1-x) = 1-smoothTransition x := by
  have h := smoothTransition.pos_denom x
  unfold smoothTransition
  rw [sub_sub_cancel,eq_sub_iff_add_eq,add_comm (expNegInvGlue (1-x)) (expNegInvGlue x),
    ← add_div]
  rw [add_comm]; exact div_self h.ne'

theorem flat_right {f f' : ℝ → ℝ} {κ c : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, κ ≤ x → f x = c) (x : ℝ) (hx : κ ≤ x) : f' x = 0 := by
  have h₁ : HasDerivWithinAt f (f' x) (Ici x) x := (hd x).hasDerivWithinAt
  have h₂ : HasDerivWithinAt f 0 (Ici x) x :=
    (hasDerivWithinAt_const x (Ici x) c).congr (fun y hy => h y (hx.trans hy)) (h x hx)
  exact (uniqueDiffOn_Ici x x self_mem_Ici).eq_deriv _ h₁ h₂

theorem flat_left {f f' : ℝ → ℝ} {κ c : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, x ≤ κ → f x = c) (x : ℝ) (hx : x ≤ κ) : f' x = 0 := by
  have h₁ : HasDerivWithinAt f (f' x) (Iic x) x := (hd x).hasDerivWithinAt
  have h₂ : HasDerivWithinAt f 0 (Iic x) x :=
    (hasDerivWithinAt_const x (Iic x) c).congr (fun y hy => h y (le_trans hy hx)) (h x hx)
  exact (uniqueDiffOn_Iic x x self_mem_Iic).eq_deriv _ h₁ h₂

theorem exists_step {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ g G g' g'' : ℝ → ℝ, SymStep g G g' g'' κ := by
  let g := fun x : ℝ => smoothTransition ((x/κ+1)/2)
  have hg : ContDiff ℝ 3 g := smoothTransition.contDiff.comp (by fun_prop)
  have c₁ : ContDiff ℝ 2 (deriv g) := ContDiff.deriv' (n := 2) (by norm_num; exact hg)
  have c₂ : ContDiff ℝ 1 (deriv (deriv g)) := ContDiff.deriv' (n := 1) (by norm_num; exact c₁)
  have c₃ : Continuous (deriv (deriv (deriv g))) := c₂.continuous_deriv le_rfl
  have d₁ (x : ℝ) : HasDerivAt g (deriv g x) x :=
    (hg.differentiable (by norm_num) x).hasDerivAt
  have d₂ (x : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    (c₁.differentiable (by norm_num) x).hasDerivAt
  have d₃ (x : ℝ) : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) x) x :=
    (c₂.differentiable (by norm_num) x).hasDerivAt
  have hr (x : ℝ) (hx : κ ≤ x) : g x = 1 := smoothTransition.one_of_one_le (by
    have : 1 ≤ x/κ := by rwa [le_div_iff₀ hκ,one_mul]
    linarith)
  have hl (x : ℝ) (hx : x ≤ -κ) : g x = 0 := smoothTransition.zero_of_nonpos (by
    have : x/κ ≤ -1 := by rw [div_le_iff₀ hκ]; linarith
    linarith)
  have hs (x : ℝ) : g (-x) = 1-g x := by
    simp only [g]; rw [← transition_symm]; congr 1; ring
  let G := fun x => ∫ y in (-κ)..x, g y
  have hG (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  have hGκ : G κ = κ := by
    have h₁ : ∫ y in (-κ)..κ, g (-y) = G κ := by
      rw [intervalIntegral.integral_comp_neg (fun y => g y),neg_neg]
    have h₂ : ∫ y in (-κ)..κ, g (-y) = 2*κ-G κ := by
      simp only [hs]
      rw [intervalIntegral.integral_sub (by simp) (hg.continuous.intervalIntegrable _ _)]
      simp [G]; ring
    linarith
  have hGr (x : ℝ) (hx : κ ≤ x) : G x = x := by
    have h₁ : G x = G κ+∫ y in κ..x, g y := (intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable _ _) (hg.continuous.intervalIntegrable _ _)).symm
    have h₂ : ∫ y in κ..x, g y = ∫ _ in κ..x, (1:ℝ) :=
      intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le hx] at hy; exact hr y hy.1
    rw [h₁,h₂,hGκ]; simp
  have r₁ := flat_right d₁ hr
  have r₂ := flat_right d₂ r₁
  have r₃ := flat_right d₃ r₂
  have l₁ := flat_left d₁ hl
  have l₂ := flat_left d₂ l₁
  have l₃ := flat_left d₃ l₂
  refine ⟨g,G,deriv g,deriv (deriv g),hG,d₁,d₂,c₂.continuous,?_,
    fun x => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,hs,hκ,hκ₁,
    fun x hx => ⟨hGr x hx,hr x hx,r₁ x hx,r₂ x hx⟩⟩
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-κ) κ) c₃.continuousOn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith,hκ.le⟩)
  refine ⟨B,fun x y => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := B)
    (fun z _ => (d₃ z).hasDerivWithinAt) (fun z _ => by
      by_cases h₁ : z ≤ -κ
      · rw [l₃ z h₁,norm_zero]; exact hB₀
      by_cases h₂ : κ ≤ z
      · rw [r₃ z h₂,norm_zero]; exact hB₀
      exact hB z ⟨by linarith,by linarith⟩) (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this

variable {g G g' g'' : ℝ → ℝ} {κ : ℝ}

theorem SymStep.left (h : SymStep g G g' g'' κ) (x : ℝ) (hx : x ≤ -κ) :
    G x = 0 ∧ g x = 0 ∧ g' x = 0 ∧ g'' x = 0 := by
  have hg (x : ℝ) (hx : x ≤ -κ) : g x = 0 := by
    have := h.symm (-x); rw [neg_neg] at this
    rw [this,(h.right (-x) (by linarith)).2.1]; ring
  have h₁ := flat_left h.dg hg
  have h₂ := flat_left h.dg' h₁
  refine ⟨?_,hg x hx,h₁ x hx,h₂ x hx⟩
  have e (x : ℝ) : HasDerivAt (fun x => G x-(G (-x)+x)) (g x-(-g (-x)+1)) x :=
    (h.dG x).sub ((comp_neg h.dG x).add (hasDerivAt_id x))
  have hz : ∀ x, g x-(-g (-x)+1) = 0 := fun x => by rw [h.symm]; ring
  have hc : ∀ x y, (fun x => G x-(G (-x)+x)) x = (fun x => G x-(G (-x)+x)) y :=
    is_const_of_deriv_eq_zero (fun x => (e x).differentiableAt)
      fun x => by rw [(e x).deriv,hz]
  have h₃ := hc x 0
  simp only [neg_zero,add_zero,sub_self] at h₃
  have h₄ := (h.right (-x) (by linarith)).1
  linarith

/-- The step at scale `κ` in the variable `x/ρ` is a `Profile`. -/
theorem SymStep.profile (h : SymStep g G g' g'' κ) : ∃ B, 1 ≤ B ∧ ∀ ρ, 1/2 ≤ ρ → ρ ≤ 1 →
    Profile (fun x => g (x/ρ)) (fun x => ρ*G (x/ρ)) (fun x => g' (x/ρ)/ρ)
      (fun x => g'' (x/ρ)/ρ/ρ) B := by
  have cg' : Continuous g' := continuous_iff_continuousAt.mpr fun x => (h.dg' x).continuousAt
  have bd {f : ℝ → ℝ} (hc : Continuous f) (hl : ∀ x, x ≤ -κ → f x = 0)
      (hr : ∀ x, κ ≤ x → f x = 0) : ∃ B, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-κ) κ) hc.continuousOn
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith [h.pos],h.pos.le⟩)
    refine ⟨B,hB₀,fun z => ?_⟩
    by_cases h₁ : z ≤ -κ
    · rw [hl z h₁,abs_zero]; exact hB₀
    by_cases h₂ : κ ≤ z
    · rw [hr z h₂,abs_zero]; exact hB₀
    exact hB z ⟨by linarith,by linarith⟩
  obtain ⟨B₁,p₁,b₁⟩ := bd cg' (fun x hx => (h.left x hx).2.2.1) fun x hx => (h.right x hx).2.2.1
  obtain ⟨B₂,p₂,b₂⟩ := bd h.cont (fun x hx => (h.left x hx).2.2.2)
    fun x hx => (h.right x hx).2.2.2
  obtain ⟨B₃,b₃⟩ := h.lip
  have p₃ : 0 ≤ B₃ := by have := (abs_nonneg _).trans (b₃ 1 0); simpa using this
  refine ⟨1+2*B₁+4*B₂+8*B₃,by linarith,fun ρ hρ hρ₁ => ?_⟩
  set B := 1+2*B₁+4*B₂+8*B₃ with hBd
  have hρ₀ : 0 < ρ := by linarith
  have i₁ : 1/ρ ≤ 2 := by rw [div_le_iff₀ hρ₀]; linarith
  have i₀ : 0 < 1/ρ := by positivity
  have sc {f : ℝ → ℝ} {f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
      HasDerivAt (fun x => f (x/ρ)) (f' (x/ρ)/ρ) x := by
    have := (hf (x/ρ)).scomp x ((hasDerivAt_id x).div_const ρ)
    refine this.congr_deriv ?_
    simp; ring
  have a₀ (x : ℝ) : HasDerivAt (fun x => ρ*G (x/ρ)) (g (x/ρ)) x := by
    refine ((sc h.dG x).const_mul ρ).congr_deriv ?_
    field_simp
  have a₁ (x : ℝ) : HasDerivAt (fun x => g' (x/ρ)/ρ) (g'' (x/ρ)/ρ/ρ) x :=
    (sc h.dg' x).div_const ρ
  have e₁ (x : ℝ) : |g' (x/ρ)/ρ| ≤ B := by
    have e : g' (x/ρ)/ρ = 1/ρ*g' (x/ρ) := by ring
    rw [e,abs_mul,abs_of_pos i₀]
    have := mul_le_mul i₁ (b₁ (x/ρ)) (abs_nonneg _) (by norm_num); linarith
  have e₂ (x : ℝ) : |g'' (x/ρ)/ρ/ρ| ≤ B := by
    have e : g'' (x/ρ)/ρ/ρ = (1/ρ)^2*g'' (x/ρ) := by ring
    rw [e,abs_mul,abs_of_nonneg (by positivity)]
    have := mul_le_mul (pow_le_pow_left₀ i₀.le i₁ 2) (b₂ (x/ρ)) (abs_nonneg _) (by norm_num)
    linarith
  have hlip (x y : ℝ) : |g' (x/ρ)/ρ-g' (y/ρ)/ρ| ≤ B*|x-y| := by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := B)
      (fun z _ => (a₁ z).hasDerivWithinAt) (fun z _ => by rw [Real.norm_eq_abs]; exact e₂ z)
      (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using this
  have k₁ {x : ℝ} (hx : x ≤ -1) : x/ρ ≤ -κ := by
    rw [div_le_iff₀ hρ₀]; nlinarith [h.pos,h.le]
  have k₂ {x : ℝ} (hx : 1 ≤ x) : κ ≤ x/ρ := by
    rw [le_div_iff₀ hρ₀]; nlinarith [h.pos,h.le]
  refine ⟨⟨a₀,sc h.dg,hlip,fun x => ?_,e₁⟩,⟨sc h.dg,a₁,fun x y => ?_,e₁,e₂⟩,
    fun x => h.mem _,fun x hx => ?_,fun x hx => ?_⟩
  · have := h.mem (x/ρ)
    rw [abs_of_nonneg this.1]; linarith
  · have e : g'' (x/ρ)/ρ/ρ-g'' (y/ρ)/ρ/ρ = (1/ρ)^2*(g'' (x/ρ)-g'' (y/ρ)) := by ring
    rw [e,abs_mul,abs_of_nonneg (by positivity)]
    have e₃ : |x/ρ-y/ρ| = 1/ρ*|x-y| := by
      rw [← sub_div,abs_div,abs_of_pos hρ₀]; ring
    have h₅ := b₃ (x/ρ) (y/ρ)
    rw [e₃] at h₅
    calc _ ≤ (1/ρ)^2*(B₃*(1/ρ*|x-y|)) := mul_le_mul_of_nonneg_left h₅ (by positivity)
      _ = (1/ρ)^3*(B₃*|x-y|) := by ring
      _ ≤ 2^3*(B₃*|x-y|) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ i₀.le i₁ 3)
          (by positivity)
      _ ≤ _ := by
          have : 0 ≤ (1+2*B₁+4*B₂)*|x-y| := by positivity
          rw [hBd]; linarith
  · obtain ⟨q₁,q₂,q₃,q₄⟩ := h.left _ (k₁ hx); simp [q₁,q₂,q₃,q₄]
  · obtain ⟨q₁,q₂,q₃,q₄⟩ := h.right _ (k₂ hx)
    simp only [q₁,q₂,q₃,q₄]
    refine ⟨by field_simp,trivial,by simp,by simp⟩

end WindowHomogeneous
