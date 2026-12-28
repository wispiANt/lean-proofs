module

public import Mathlib.Analysis.Calculus.MeanValue
public import Joined.Long.Contrast
public import Joined.Long.Transfer

@[expose] public section

/-! §§33.1–33.2. The two one-row expressions to which the transfer is applied satisfy
the increment condition, including the kink at zero. -/

open Finset MeasureTheory intervalIntegral

namespace WindowLong

theorem gauss_hasDerivAt (c x : ℝ) : HasDerivAt (gauss c) (-(c * x) * gauss c x) x := by
  have h : HasDerivAt (fun x : ℝ => -(c * x^2) / 2) (-(c * x)) x := by
    have := ((hasDerivAt_pow 2 x).const_mul c).neg.div_const 2
    convert this using 1
    push_cast; ring
  have := h.exp
  unfold gauss
  convert this using 1
  ring

theorem gauss_le_one {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : gauss c x ≤ 1 :=
  Real.exp_le_one_iff.mpr (by have := mul_nonneg hc (sq_nonneg x); linarith)

theorem gauss_deriv_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |-(c * x) * gauss c x| ≤ 1 + c := by
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hc, abs_of_pos (gauss_pos c x)]
  have h1 := Real.add_one_le_exp (c * x^2 / 2)
  have h2 : gauss c x * Real.exp (c * x^2 / 2) = 1 := by
    unfold gauss; rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  have h3 : c * |x| ≤ (1 + c) * (c * x^2 / 2 + 1) := by
    rw [← sq_abs x]
    have h4 := mul_nonneg hc (sq_nonneg (|x| - 1))
    have h5 : 0 ≤ c * (c * |x|^2) := by positivity
    nlinarith only [h4, h5, hc]
  have h6 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + c)
  calc _ ≤ (1 + c) * Real.exp (c * x^2 / 2) * gauss c x :=
        mul_le_mul_of_nonneg_right (h3.trans h6) (gauss_pos c x).le
    _ = (1 + c) * (gauss c x * Real.exp (c * x^2 / 2)) := by ring
    _ = _ := by rw [h2, mul_one]

theorem gauss_lipschitz {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    |gauss c x - gauss c y| ≤ (1 + c) * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := gauss c) (s := Set.univ)
    (C := 1 + c) (fun z _ => (gauss_hasDerivAt c z).hasDerivWithinAt)
    (fun z _ => gauss_deriv_le hc z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using this

/-- The weight `φ(x) exp(-A |x|)` of (33.1) is bounded and Lipschitz. -/
theorem weight_lipschitz {c A : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (x y : ℝ) :
    |gauss c x * Real.exp (-(A * |x|)) - gauss c y * Real.exp (-(A * |y|))| ≤
      (1 + c + A) * |x - y| := by
  have hexp : |Real.exp (-(A * |x|)) - Real.exp (-(A * |y|))| ≤ A * |x - y| := by
    have key (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
        Real.exp (-(A * u)) - Real.exp (-(A * v)) ≤ A * (v - u) := by
      have h1 := Real.add_one_le_exp (-(A * (v - u)))
      have h2 : Real.exp (-(A * v)) = Real.exp (-(A * u)) * Real.exp (-(A * (v - u))) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(A * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := mul_nonneg hA hu; linarith)
      have h4 : 0 ≤ A * (v - u) := mul_nonneg hA (by linarith)
      rw [h2]
      nlinarith only [h1, h3, h4, Real.exp_pos (-(A * u))]
    have hmono (u v : ℝ) (huv : u ≤ v) : Real.exp (-(A * v)) ≤ Real.exp (-(A * u)) :=
      Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left huv hA; linarith)
    have habs := abs_abs_sub_abs_le_abs_sub x y
    have h5 := mul_le_mul_of_nonneg_left habs hA
    rcases le_total |x| |y| with h | h
    · rw [abs_of_nonneg (by linarith [hmono _ _ h])]
      rw [abs_of_nonpos (by linarith : |x| - |y| ≤ 0)] at h5
      linarith [key _ _ (abs_nonneg x) h]
    · rw [abs_of_nonpos (by linarith [hmono _ _ h])]
      rw [abs_of_nonneg (by linarith : 0 ≤ |x| - |y|)] at h5
      linarith [key _ _ (abs_nonneg y) h]
  have e : gauss c x * Real.exp (-(A * |x|)) - gauss c y * Real.exp (-(A * |y|)) =
      (gauss c x - gauss c y) * Real.exp (-(A * |x|)) +
        gauss c y * (Real.exp (-(A * |x|)) - Real.exp (-(A * |y|))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (gauss_pos c y)]
  have h1 : Real.exp (-(A * |x|)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg hA (abs_nonneg x); linarith)
  have h2 := mul_le_mul (gauss_lipschitz hc x y) h1 (Real.exp_pos _).le (by positivity)
  have h3 := mul_le_mul (gauss_le_one hc y) hexp (abs_nonneg _) zero_le_one
  linarith

/-- The integrand `e² φ(x) exp(-A|x|)` of (33.1). -/
theorem square_strip {c A w : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hw : w ≤ 1) :
    StripIncrement (fun v x => (v - x)^2 * (gauss c x * Real.exp (-(A * |x|)))) (3 + c + A) w := by
  intro v x x' _ h'
  set h := fun x => gauss c x * Real.exp (-(A * |x|)) with hh
  have h0 (y : ℝ) : 0 ≤ h y := mul_nonneg (gauss_pos c y).le (Real.exp_pos _).le
  have h1 (y : ℝ) : h y ≤ 1 := by
    have : Real.exp (-(A * |y|)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hA (abs_nonneg y); linarith)
    exact mul_le_one₀ (gauss_le_one hc y) (Real.exp_pos _).le this
  have e : (v - x)^2 * h x - (v - x')^2 * h x' =
      (x' - x) * ((v - x) + (v - x')) * h x + (v - x')^2 * (h x - h x') := by ring
  change |(v - x)^2 * h x - (v - x')^2 * h x'| ≤ _
  rw [e]
  refine (abs_add_le _ _).trans ?_
  set d := |x - x'| with hd
  set g := |v - x'| with hg
  have hd0 : 0 ≤ d := abs_nonneg _
  have hg0 : 0 ≤ g := abs_nonneg _
  have a1 : |(v - x) + (v - x')| ≤ 2 * (g + d) := by
    have : (v - x) + (v - x') = 2 * (v - x') - (x - x') := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]; linarith
  have a2 : |(x' - x) * ((v - x) + (v - x')) * h x| ≤ d * (2 * (g + d)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (h0 x), abs_sub_comm x' x]
    refine (mul_le_of_le_one_right (by positivity) (h1 x)).trans ?_
    exact mul_le_mul_of_nonneg_left a1 hd0
  have a3 : |(v - x')^2 * (h x - h x')| ≤ g * ((1 + c + A) * d) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have : |v - x'|^2 ≤ g := by
      rw [sq]; exact mul_le_of_le_one_right hg0 (h'.trans hw)
    exact mul_le_mul this (weight_lipschitz hc hA x x') (abs_nonneg _) hg0
  have : 0 ≤ (1 + c + A) * d^2 := by positivity
  nlinarith only [a2, a3, this]

/-- The nonlinear part `R(x, T/P - x)`. -/
theorem rest_strip {c : ℝ} (hc : 0 ≤ c) (w : ℝ) :
    StripIncrement (fun v x => taylorRest c x (v - x)) (1 + c) w := by
  intro v x x' _ _
  have hprim (y : ℝ) : HasDerivAt (gaussPrim c) (gauss c y) y :=
    integral_hasDerivAt_right ((gauss_continuous c).intervalIntegrable _ _)
      ((gauss_continuous c).stronglyMeasurableAtFilter _ _) (gauss_continuous c).continuousAt
  have hder (y : ℝ) : HasDerivAt (fun x => taylorRest c x (v - x))
      ((v - y) * (c * y * gauss c y)) y := by
    have h1 : HasDerivAt (fun x => v - x) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub v
    have h2 := ((hprim y).const_sub (gaussPrim c v)).sub (h1.mul (gauss_hasDerivAt c y))
    convert h2 using 1
    · funext z
      simp only [taylorRest, Pi.sub_apply, Pi.mul_apply]
      rw [show z + (v - z) = v by ring]
    · ring
  have hbound : ∀ y ∈ Set.uIcc x' x, ‖(v - y) * (c * y * gauss c y)‖ ≤
      (|v - x'| + |x - x'|) * (1 + c) := by
    intro y hy
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · have : v - y = (v - x') - (y - x') := by ring
      rw [this]
      exact (abs_sub _ _).trans (add_le_add le_rfl (Set.abs_sub_left_of_mem_uIcc hy))
    · have := gauss_deriv_le hc y
      rwa [neg_mul, abs_neg] at this
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => taylorRest c x (v - x)) (s := Set.uIcc x' x)
    (fun z _ => (hder z).hasDerivWithinAt) hbound (convex_uIcc _ _)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  refine this.trans_eq (by ring)

/-- Near the origin the nonlinear part is `O(δ u²)`. In §33.2 this is the region `|x| < 4δ`. -/
theorem rest_near_zero {c x u δ : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ 4 * δ) (hu : |u| ≤ 3 * δ) :
    |taylorRest c x u| ≤ 7 * c * δ * u^2 := by
  have hδ : 0 ≤ δ := by linarith [abs_nonneg u]
  have hprim (y : ℝ) : HasDerivAt (gaussPrim c) (gauss c y) y :=
    integral_hasDerivAt_right ((gauss_continuous c).intervalIntegrable _ _)
      ((gauss_continuous c).stronglyMeasurableAtFilter _ _) (gauss_continuous c).continuousAt
  have hin (s : ℝ) (hs : s ∈ Set.uIcc 0 u) : |s| ≤ |u| := by
    have := Set.abs_sub_left_of_mem_uIcc hs
    simpa using this
  have hlip : ∀ s ∈ Set.uIcc 0 u, |gauss c (x + s) - gauss c x| ≤ 7 * c * δ * |u| := by
    intro s hs
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => gauss c (x + s))
      (f' := fun s => -(c * (x + s)) * gauss c (x + s)) (s := Set.uIcc 0 u) (C := 7 * c * δ)
      (fun z _ => ((gauss_hasDerivAt c (x + z)).comp_const_add x z).hasDerivWithinAt)
      (fun z hz => by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg hc,
          abs_of_pos (gauss_pos c _)]
        have h1 : |x + z| ≤ 7 * δ := (abs_add_le _ _).trans (by linarith [hin z hz])
        calc _ ≤ c * |x + z| := mul_le_of_le_one_right (by positivity) (gauss_le_one hc _)
          _ ≤ c * (7 * δ) := mul_le_mul_of_nonneg_left h1 hc
          _ = _ := by ring)
      (convex_uIcc _ _) Set.left_mem_uIcc hs
    simp only [add_zero, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hin s hs) (by positivity))
  rw [taylorRest_eq]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
    (f := fun s => gauss c (x + s) - gauss c x) (C := 7 * c * δ * |u|)
    fun s hs => hlip s (Set.uIoc_subset_uIcc hs)
  rw [Real.norm_eq_abs, sub_zero] at this
  refine this.trans_eq ?_
  rw [mul_assoc (7 * c * δ), ← sq, sq_abs]

end WindowLong
