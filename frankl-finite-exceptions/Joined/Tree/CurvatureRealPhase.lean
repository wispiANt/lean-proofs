module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Joined.Tree.CurvatureFourierExpectation

@[expose] public section

namespace WindowTree

private theorem curvature_phase_taylor (f f' : ℝ → ℝ) (D : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hLip : ∀ x y, |f' x-f' y| ≤ D*|x-y|) (hD : 0 ≤ D) (x y : ℝ) :
    |f (x+y)-f x-f' x*y| ≤ D*y^2 := by
  let q (z : ℝ) := f z-f x-f' x*(z-x)
  have hq (z : ℝ) : HasDerivAt q (f' z-f' x) z := by
    have hh := ((hf z).sub_const (f x)).sub (((hasDerivAt_id z).sub_const x).const_mul (f' x))
    convert hh using 1
    · funext u
      rfl
    · simp
  let S := Set.Icc (min x (x+y)) (max x (x+y))
  have hb (z : ℝ) (hz : z ∈ S) : ‖deriv q z‖ ≤ D*|y| := by
    rw [(hq z).deriv,Real.norm_eq_abs]
    refine (hLip z x).trans (mul_le_mul_of_nonneg_left ?_ hD)
    have hc := Set.mem_Icc.mp hz
    rcases le_total x (x+y) with h | h
    · rw [min_eq_left h,max_eq_right h] at hc
      rw [abs_of_nonneg (by linarith : 0 ≤ y),abs_of_nonneg (by linarith [hc.1] : 0 ≤ z-x)]
      linarith [hc.2]
    · rw [min_eq_right h,max_eq_left h] at hc
      rw [abs_of_nonpos (by linarith : y ≤ 0),abs_of_nonpos (by linarith [hc.2] : z-x ≤ 0)]
      linarith [hc.1]
  have h := (convex_Icc (min x (x+y)) (max x (x+y))).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hq z).differentiableAt) hb
    (Set.mem_Icc.mpr ⟨min_le_left ..,le_max_left ..⟩)
    (Set.mem_Icc.mpr ⟨min_le_right ..,le_max_right ..⟩)
  have h₀ : q x = 0 := by simp [q]
  have h₁ : q (x+y) = f (x+y)-f x-f' x*y := by dsimp [q]; ring
  simpa only [h₀,h₁,sub_zero,Real.norm_eq_abs,add_sub_cancel_left,mul_assoc,← pow_two,sq_abs] using h

/-- Each real component of a Fourier phase has bounded derivative,
quadratic Taylor remainder and Lipschitz bound at one frequency. -/
theorem curvature_real_phase_bounds (t : ℝ) :
    let B := 1+(2*Real.pi*t)^2
    let p := fun x => (phase t x).re
    let q := fun x => (phase t x).im
    let Works := fun (f : ℝ → ℝ) => ∃ f' : ℝ → ℝ,
      (∀ x, |f x| ≤ 1) ∧ (∀ x, |f' x| ≤ B) ∧
      (∀ x y, |f (x+y)-f x-f' x*y| ≤ B*y^2) ∧
      (∀ x y, |f (x+y)-f x| ≤ B*|y|)
    Works p ∧ Works q := by
  intro B p q Works
  let a := 2*Real.pi*t
  let p' (x : ℝ) := -a*Real.sin (a*x)
  let q' (x : ℝ) := a*Real.cos (a*x)
  have hp (x : ℝ) : p x = Real.cos (a*x) := Complex.exp_ofReal_mul_I_re (a*x)
  have hq (x : ℝ) : q x = Real.sin (a*x) := Complex.exp_ofReal_mul_I_im (a*x)
  have hD : |a| ≤ B := by
    dsimp only [B,a]
    rw [← sq_abs (2*Real.pi*t)]
    nlinarith only [sq_nonneg (|(2*Real.pi*t)|-1)]
  have ha : a^2 ≤ B := by dsimp only [a,B]; linarith
  have hpLip (x y : ℝ) : |p x-p y| ≤ |a| *|x-y| := by
    rw [hp,hp,← abs_mul,mul_sub]
    exact Real.abs_cos_sub_cos_le _ _
  have hqLip (x y : ℝ) : |q x-q y| ≤ |a| *|x-y| := by
    rw [hq,hq,← abs_mul,mul_sub]
    exact Real.abs_sin_sub_sin_le _ _
  have hpd (x : ℝ) : HasDerivAt p (p' x) x := by
    rw [show p = fun y => Real.cos (a*y) from funext hp]
    have h := (Real.hasDerivAt_cos (a*x)).comp x ((hasDerivAt_id x).const_mul a)
    convert h using 1 <;> first | rfl | (dsimp only [p']; ring)
  have hqd (x : ℝ) : HasDerivAt q (q' x) x := by
    rw [show q = fun y => Real.sin (a*y) from funext hq]
    have h := (Real.hasDerivAt_sin (a*x)).comp x ((hasDerivAt_id x).const_mul a)
    convert h using 1 <;> first | rfl | (dsimp only [q']; ring)
  have hp'd (x y : ℝ) : |p' x-p' y| ≤ a^2*|x-y| := by
    rw [show p' x-p' y = -a*(q x-q y) by rw [hq,hq]; dsimp only [p']; ring,abs_mul,abs_neg]
    exact (mul_le_mul_of_nonneg_left (hqLip x y) (abs_nonneg a)).trans_eq
      (by rw [← mul_assoc,← sq,sq_abs])
  have hq'd (x y : ℝ) : |q' x-q' y| ≤ a^2*|x-y| := by
    rw [show q' x-q' y = a*(p x-p y) by rw [hp,hp]; dsimp only [q']; ring,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hpLip x y) (abs_nonneg a)).trans_eq
      (by rw [← mul_assoc,← sq,sq_abs])
  refine ⟨⟨p',fun x => (hp x).symm ▸ Real.abs_cos_le_one _,?_,?_,?_⟩,
    ⟨q',fun x => (hq x).symm ▸ Real.abs_sin_le_one _,?_,?_,?_⟩⟩
  · intro x
    dsimp only [p']; rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hD
  · exact fun x y => (curvature_phase_taylor p p' _ hpd hp'd (sq_nonneg _) x y).trans
      (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  · intro x y
    have h := (hpLip (x+y) x).trans (mul_le_mul_of_nonneg_right hD (abs_nonneg _))
    simpa only [add_sub_cancel_left] using h
  · intro x
    dsimp only [q']; rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hD
  · exact fun x y => (curvature_phase_taylor q q' _ hqd hq'd (sq_nonneg _) x y).trans
      (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  · intro x y
    have h := (hqLip (x+y) x).trans (mul_le_mul_of_nonneg_right hD (abs_nonneg _))
    simpa only [add_sub_cancel_left] using h

end WindowTree
