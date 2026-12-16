module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section


open Real
namespace EK.Trig
noncomputable section

private lemma inc (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hd : ∀ t : ℝ, 0 < t → 0 ≤ deriv f t) (x : ℝ) (hx : 0 ≤ x) :
    f 0 ≤ f x := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hf.continuous.continuousOn
    hf.differentiableOn _ (by simp : (0:ℝ) ∈ Set.Ici 0) (show x ∈ Set.Ici 0 from hx) hx
  simpa only [interior_Ici, Set.mem_Ioi] using hd

lemma cos_four {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1-x^2/2+x^4/24 := by
  have h := inc (fun y => 1-y^2/2+y^4/24-cos y) (by fun_prop) (by
    intro t ht
    simp (disch := fun_prop)
    linarith [sin_ge_sub_cube ht.le]) x hx
  simp only [cos_zero] at h
  linarith

lemma sin_five {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x-x^3/6+x^5/120 := by
  have h := inc (fun y => y-y^3/6+y^5/120-sin y) (by fun_prop) (by
    intro t ht
    simp (disch := fun_prop)
    linarith [cos_four ht.le]) x hx
  simp only [sin_zero] at h
  linarith

def T (x : ℝ) := 1-x/2+x^2/24-x^3/720
def slope (x : ℝ) := -1/2+x/12-x^2/240

lemma lower (x : ℝ) : T (x^2) ≤ cos x := by
  have h := inc (fun y => cos y - (1-y^2/2+y^4/24-y^6/720)) (by fun_prop) (by
    intro t ht
    simp (disch := fun_prop)
    linarith [sin_five ht.le]) |x| (abs_nonneg x)
  rw [cos_abs, cos_zero, show |x|^6 = (x^2)^3 by rw [← sq_abs x, ← pow_mul],
    show |x|^4 = (x^2)^2 by rw [← sq_abs x, ← pow_mul], sq_abs] at h
  unfold T
  linarith

lemma slope_neg (x : ℝ) : slope x ≤ 0 := by
  unfold slope
  nlinarith [sq_nonneg (x-10)]

lemma support {u v : ℝ} (hu : u ≤ 9) (hv : v ≤ 9) :
    T u + slope u*(v-u) ≤ T v := by
  unfold T slope
  have hp : 0 ≤ 30-2*u-v := by linarith
  nlinarith only [mul_nonneg hp (sq_nonneg (v-u))]

/-- A global supporting line in the squared argument, even past the first minimum. -/
theorem tangent {u : ℝ} (hu : u ≤ 9) (x : ℝ) :
    T u + slope u*(x^2-u) ≤ cos x := by
  rcases le_total (x^2) 9 with hv | hv
  · exact (support hu hv).trans (lower x)
  have h9 : T 9 ≤ -1 := by norm_num [T]
  linarith only [support hu le_rfl, h9, neg_one_le_cos x,
    mul_nonpos_of_nonpos_of_nonneg (slope_neg u) (sub_nonneg.mpr hv)]

private lemma chord {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/3) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ π) :
    3*x*sin a ≤ sin (3*x*a) := by
  simpa only [smul_eq_mul, mul_zero, sin_zero, zero_add] using
    strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩ ⟨ha,ha'⟩
      (show 0 ≤ 1-3*x by linarith) (show 0 ≤ 3*x by positivity) (by ring)

lemma cos_upper {x : ℝ} (hx : |x| ≤ 1/3) :
    cos (2*π*x) ≤ 1 - 27/2*x^2 := by
  have h := chord (abs_nonneg x) hx (show 0 ≤ π/3 by positivity) (by linarith [pi_pos])
  rw [sin_pi_div_three, show 3*|x| *(π/3) = |π*x| by rw [abs_mul, abs_of_pos pi_pos]; ring] at h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [show 2*π*x = 2*(π*x) by ring, cos_two_mul]
  have e : (3*|x| *(√3/2))^2 = 27/4*x^2 := by
    rw [mul_pow, div_pow, mul_pow, sq_abs, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have es : sin |π*x| ^ 2 = sin (π*x)^2 := by
    rcases le_total 0 (π*x) with hp|hp
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hp, sin_neg, neg_sq]
  rw [e, es] at hs
  nlinarith [sin_sq_add_cos_sq (π*x)]

private lemma sin_upper {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 21/10) :
    sin y - 56/100*y ≤ 31/100 := by
  have h : y^3+2*y^2-17*y-36 ≤ 0 := by
    linarith [pow_le_pow_left₀ hy hu 3, pow_le_pow_left₀ hy hu 2]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (y-1)) h, sin_five hy, hy]

private lemma sin_pos_case {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/3) :
    |sin (2*π*x) - 56/100*(2*π*x)| ≤ 31/100 := by
  have h := chord hx hu (show 0 ≤ 2*π/3 by positivity) (by linarith [pi_pos])
  rw [show 3*x*(2*π/3) = 2*π*x by ring, show 2*π/3 = π-π/3 by ring,
    sin_pi_sub, sin_pi_div_three] at h
  have hπ : π < 22/7 := by linarith [pi_lt_d2, pi_lt_d4]
  have h' : (866/1000:ℝ) ≤ √3/2 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), sqrt_nonneg (3:ℝ)]
  rw [abs_le]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h' hx, mul_le_mul_of_nonneg_right hπ.le hx],
    sin_upper (by positivity) (by nlinarith)⟩

lemma sin_error {x : ℝ} (hu : |x| ≤ 1/3) :
    |sin (2*π*x) - 56/100*(2*π*x)| ≤ 31/100 := by
  rcases le_total 0 x with h|h
  · exact sin_pos_case h ((le_abs_self x).trans hu)
  have ht := sin_pos_case (neg_nonneg.mpr h) ((neg_le_abs x).trans hu)
  rwa [mul_neg, sin_neg, mul_neg, neg_sub_neg, abs_sub_comm] at ht

end
end EK.Trig
