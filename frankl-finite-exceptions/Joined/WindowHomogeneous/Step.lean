module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Joined.WindowHomogeneous.PairStep

@[expose] public section

/-! A `C^{1,1}` step `g` with `g-1/2` odd, its primitive, and the localized Taylor bounds. -/

namespace WindowHomogeneous

open Set

theorem taylor_one {f f' : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hl : ∀ x y, |f' x-f' y| ≤ Λ*|x-y|) (u x : ℝ) :
    |f (x+u)-f u-x*f' u| ≤ Λ*x^2 := by
  have hd (z : ℝ) : HasDerivAt (fun z => f z-(z-u)*f' u) (f' z-f' u) z := by
    refine ((hf z).sub (((hasDerivAt_id z).sub_const u).mul_const (f' u))).congr_deriv ?_
    simp
  have h := (convex_uIcc u (x+u)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := Λ*|x|) (fun z _ => (hd z).hasDerivWithinAt) (fun z hz => by
      rw [Real.norm_eq_abs]
      refine (hl z u).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
      have := abs_sub_left_of_mem_uIcc hz
      rwa [add_sub_cancel_right] at this) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_right] at h
  have he : f (x+u)-x*f' u-(f u-(u-u)*f' u) = f (x+u)-f u-x*f' u := by ring
  rw [he] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc,abs_mul_abs_self,pow_two]

theorem taylor_two {f f' f'' : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hl : ∀ x y, |f'' x-f'' y| ≤ Λ*|x-y|) (u x : ℝ) :
    |f (x+u)-f u-x*f' u-x^2/2*f'' u| ≤ Λ*|x|^3 := by
  have hd (z : ℝ) : HasDerivAt (fun z => f z-(z-u)*f' u-(z-u)^2/2*f'' u)
      (f' z-f' u-(z-u)*f'' u) z := by
    have h₁ := (hasDerivAt_id z).sub_const u
    have h₂ := ((hf z).sub (h₁.mul_const (f' u))).sub (((h₁.pow 2).div_const 2).mul_const (f'' u))
    refine h₂.congr_deriv ?_
    simp
  have h := (convex_uIcc u (x+u)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := Λ*x^2) (fun z _ => (hd z).hasDerivWithinAt) (fun z hz => by
      rw [Real.norm_eq_abs]
      have h₁ := taylor_one hΛ hf' hl u (z-u)
      rw [sub_add_cancel] at h₁
      refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hΛ)
      have := abs_sub_left_of_mem_uIcc hz
      rw [add_sub_cancel_right] at this
      exact sq_le_sq.mpr this) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_right] at h
  have he : f (x+u)-x*f' u-x^2/2*f'' u-(f u-(u-u)*f' u-(u-u)^2/2*f'' u) =
      f (x+u)-f u-x*f' u-x^2/2*f'' u := by ring
  rw [he] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc,← sq_abs x]; ring

/-- `φ'' = ψ₁` is Lipschitz, and `φ' = ψ₀`, `ψ₁` are bounded. -/
structure Smooth (φ ψ₀ ψ₁ : ℝ → ℝ) (B : ℝ) : Prop where
  d₀ : ∀ x, HasDerivAt φ (ψ₀ x) x
  d₁ : ∀ x, HasDerivAt ψ₀ (ψ₁ x) x
  lip : ∀ x y, |ψ₁ x-ψ₁ y| ≤ B*|x-y|
  b₀ : ∀ x, |ψ₀ x| ≤ B
  b₁ : ∀ x, |ψ₁ x| ≤ B

variable {φ ψ₀ ψ₁ : ℝ → ℝ} {B τ : ℝ}

theorem Smooth.nonneg (h : Smooth φ ψ₀ ψ₁ B) : 0 ≤ B := (abs_nonneg _).trans (h.b₀ 0)

theorem Smooth.lip₀ (h : Smooth φ ψ₀ ψ₁ B) (x y : ℝ) : |ψ₀ x-ψ₀ y| ≤ B*|x-y| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := B)
    (fun z _ => (h.d₁ z).hasDerivWithinAt) (fun z _ => by rw [Real.norm_eq_abs]; exact h.b₁ z)
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this

/-- Localization to `u ≥ -a` and to `u ≤ a`. -/
noncomputable def above (a u : ℝ) : ℝ := if -a ≤ u then 1 else 0
noncomputable def below (a u : ℝ) : ℝ := if u ≤ a then 1 else 0

/-- Taylor bounds localized to a set `P` off which everything vanishes nearby. -/
theorem Smooth.localize (h : Smooth φ ψ₀ ψ₁ B) (hτ : 0 ≤ τ) (P P' : ℝ → Prop)
    [DecidablePred P] [DecidablePred P'] (hP : ∀ u u', |u'-u| ≤ 4*τ → P u' → P' u)
    (h₀ : ∀ u u', |u'-u| ≤ 4*τ → ¬ P u → φ u' = 0 ∧ ψ₀ u' = 0 ∧ ψ₁ u' = 0) :
    Local φ ψ₀ ψ₁ (fun u => if P u then 1 else 0) (fun u => if P' u then 1 else 0) B τ := by
  have hB := h.nonneg
  have z₀ {u : ℝ} (hu : ¬ P u) := h₀ u u (by simp; linarith) hu
  have zx {u x : ℝ} (hx : |x| ≤ τ) (hu : ¬ P u) := h₀ u (x+u)
    (by rw [add_sub_cancel_right]; linarith) hu
  refine ⟨fun u => ?_,fun u u' hu => ?_,fun u => ?_,fun u => ?_,fun u u' hu => ?_,
    fun u u' hu => ?_,fun u x hx => ?_,fun u x hx => ?_⟩
  · split_ifs <;> norm_num
  · by_cases h₁ : P u'
    · rw [ite_eq_left h₁,ite_eq_left (hP u u' hu h₁)]
    · rw [ite_eq_right h₁]; split_ifs <;> norm_num
  · split_ifs with h₁
    · rw [mul_one]; exact h.b₀ u
    · rw [(z₀ h₁).2.1]; simp
  · split_ifs with h₁
    · rw [mul_one]; exact h.b₁ u
    · rw [(z₀ h₁).2.2]; simp
  · split_ifs with h₁
    · rw [mul_one]; exact h.lip₀ _ _
    · rw [(z₀ h₁).2.1,(h₀ _ _ hu h₁).2.1]; simp
  · split_ifs with h₁
    · rw [mul_one]; exact h.lip _ _
    · rw [(z₀ h₁).2.2,(h₀ _ _ hu h₁).2.2]; simp
  · split_ifs with h₁
    · rw [mul_one]
      refine (taylor_two hB h.d₀ h.d₁ h.lip u x).trans (mul_le_mul_of_nonneg_left ?_ hB)
      calc |x|^3 = |x| *|x|^2 := by ring
        _ = |x| *x^2 := by rw [sq_abs]
        _ ≤ _ := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    · rw [(zx hx h₁).1,(z₀ h₁).1,(z₀ h₁).2.1,(z₀ h₁).2.2]; simp
  · split_ifs with h₁
    · rw [mul_one]
      refine (taylor_one hB h.d₁ h.lip u x).trans (mul_le_mul_of_nonneg_left ?_ hB)
      calc x^2 = |x| *|x| := by rw [abs_mul_abs_self,pow_two]
        _ ≤ _ := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    · rw [(zx hx h₁).2.1,(z₀ h₁).2.1,(z₀ h₁).2.2]; simp

theorem Smooth.local_above (h : Smooth φ ψ₀ ψ₁ B) (hτ : 0 ≤ τ) (hτ₁ : 8*τ ≤ 1)
    (hz : ∀ x, x ≤ -1 → φ x = 0 ∧ ψ₀ x = 0 ∧ ψ₁ x = 0) :
    Local φ ψ₀ ψ₁ (above 2) (above 3) B τ :=
  h.localize hτ (fun u => -2 ≤ u) (fun u => -3 ≤ u)
    (fun u u' hu hu' => by linarith [(abs_le.mp hu).2])
    fun u u' hu hu' => hz u' (by linarith [(abs_le.mp hu).2,not_le.mp hu'])

theorem Smooth.local_below (h : Smooth φ ψ₀ ψ₁ B) (hτ : 0 ≤ τ) (hτ₁ : 8*τ ≤ 1)
    (hz : ∀ x, 1 ≤ x → φ x = 0 ∧ ψ₀ x = 0 ∧ ψ₁ x = 0) :
    Local φ ψ₀ ψ₁ (below 2) (below 3) B τ :=
  h.localize hτ (fun u => u ≤ 2) (fun u => u ≤ 3)
    (fun u u' hu hu' => by linarith [(abs_le.mp hu).1])
    fun u u' hu hu' => hz u' (by linarith [(abs_le.mp hu).1,not_le.mp hu'])

/-- A smooth replacement `g` of `H` that equals `H` off `(-1,1)`, with primitive `G`. -/
structure Profile (g G g' g'' : ℝ → ℝ) (B : ℝ) : Prop where
  s₀ : Smooth G g g' B
  s₁ : Smooth g g' g'' B
  mem : ∀ x, 0 ≤ g x ∧ g x ≤ 1
  left : ∀ x, x ≤ -1 → G x = 0 ∧ g x = 0 ∧ g' x = 0 ∧ g'' x = 0
  right : ∀ x, 1 ≤ x → G x = x ∧ g x = 1 ∧ g' x = 0 ∧ g'' x = 0

theorem Profile.sub_one {g G g' g'' : ℝ → ℝ} (h : Profile g G g' g'' B) (hB : 1 ≤ B) :
    Smooth (fun x => G x-x) (fun x => g x-1) g' B ∧ Smooth (fun x => g x-1) g' g'' B := by
  refine ⟨⟨fun x => (h.s₀.d₀ x).sub (hasDerivAt_id x),fun x => (h.s₀.d₁ x).sub_const 1,
    h.s₀.lip,fun x => ?_,h.s₀.b₁⟩,⟨fun x => (h.s₁.d₀ x).sub_const 1,h.s₁.d₁,h.s₁.lip,
    h.s₁.b₀,h.s₁.b₁⟩⟩
  have := h.mem x
  rw [abs_le]; constructor <;> linarith

end WindowHomogeneous
