module

public import FixedProof.Scores.OddA
public import FixedProof.Scores.Score43b
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-! Lemma 42, normal part: the sum of two normal variables, and the dependence of a normal mean on the mean and the variance. -/
open MeasureTheory ProbabilityTheory LastTools

namespace Last.Sc

/-- a function with bounded second derivative that is itself of bounded slope -/
structure Tame (g g1 g2 : ℝ → ℝ) (B₁ B₂ B₃ : ℝ) : Prop where
  d1 : ∀ x, HasDerivAt g (g1 x) x
  d2 : ∀ x, HasDerivAt g1 (g2 x) x
  b1 : ∀ x, |g1 x| ≤ B₁
  b2 : ∀ x, |g2 x| ≤ B₂
  lip : ∀ x y, |g2 x - g2 y| ≤ B₃ * |x - y|

variable {g g1 g2 : ℝ → ℝ} {B₁ B₂ B₃ : ℝ}

namespace Tame
variable (t : Tame g g1 g2 B₁ B₂ B₃)
include t

theorem p1 : 0 ≤ B₁ := (abs_nonneg _).trans (t.b1 0)
theorem p2 : 0 ≤ B₂ := (abs_nonneg _).trans (t.b2 0)
theorem p3 : 0 ≤ B₃ := by have := (abs_nonneg _).trans (t.lip 1 0); simpa using this
theorem cont : Continuous g := continuous_iff_continuousAt.2 fun x => (t.d1 x).continuousAt

theorem lip0 (x y : ℝ) : |g x - g y| ≤ B₁ * |x - y| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _ => (t.d1 z).hasDerivWithinAt)
    (fun z _ => t.b1 z) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using this

theorem growth (x : ℝ) : |g x| ≤ (|g 0| + B₁) * (1 + |x|) := by
  have := growth_of_deriv t.d1 t.p1 (n := 0) (fun x => by simpa using t.b1 x) x
  simpa using this

theorem int (a b : ℝ) : Integrable (fun z => g (a + b * z)) gau := by
  have := t.p1
  refine integrable_growth (by have := t.cont; fun_prop) (K := (|g 0| + B₁) * (1 + |a| + |b|)) (n := 1) fun z => (t.growth _).trans ?_
  rw [mul_assoc, pow_one]
  gcongr
  calc 1 + |a + b * z| ≤ 1 + (|a| + |b| * |z|) := by gcongr; exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ _ := by nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg z, mul_nonneg (abs_nonneg a) (abs_nonneg z)]

/-- two independent normal variables -/
theorem conv (a s s' : ℝ) : ∫ w, (∫ z, g (a + s' * w + s * z) ∂gau) ∂gau = ∫ z, g (a + √(s ^ 2 + s' ^ 2) * z) ∂gau := by
  have gc := t.cont
  have mp : ∀ c : ℝ, gau.map (c * ·) = gaussianReal 0 (.mk (c ^ 2) (sq_nonneg _)) := fun c => by
    rw [gaussianReal_map_const_mul]; simp
  have push : ∀ (c : ℝ) (f : ℝ → ℝ), Continuous f → ∫ z, f (c * z) ∂gau = ∫ z, f z ∂gaussianReal 0 (.mk (c ^ 2) (sq_nonneg _)) := fun c f hf => by
    rw [← mp c, integral_map (by fun_prop) hf.aestronglyMeasurable]
  have e : gaussianReal 0 (.mk (√(s ^ 2 + s' ^ 2) ^ 2) (sq_nonneg _)) =
      (gaussianReal 0 (.mk (s' ^ 2) (sq_nonneg _))).conv (gaussianReal 0 (.mk (s ^ 2) (sq_nonneg _))) := by
    rw [gaussianReal_conv_gaussianReal, add_zero]
    congr 1; ext; simp only [NNReal.coe_mk, NNReal.coe_add]; rw [Real.sq_sqrt (by positivity)]; ring
  rw [push (√(s ^ 2 + s' ^ 2)) (fun z => g (a + z)) (by fun_prop), e]
  have i0 : Integrable (fun z => g (a + z)) ((gaussianReal 0 (.mk (s' ^ 2) (sq_nonneg _))).conv (gaussianReal 0 (.mk (s ^ 2) (sq_nonneg _)))) := by
    rw [← e, ← mp, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact t.int a _
  rw [integral_conv i0, ← push s' (fun x => ∫ y, g (a + (x + y)) ∂gaussianReal 0 (.mk (s ^ 2) (sq_nonneg _)))]
  · congr 1; ext w
    rw [← push s fun y => g (a + (s' * w + y))]
    · congr 1; ext z; congr 1; ring
    · fun_prop
  · -- continuity of the inner mean
    have L := t.p1
    refine LipschitzWith.continuous (K := Real.toNNReal B₁) (LipschitzWith.of_dist_le_mul fun x y => ?_)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ L]
    have ii : ∀ x, Integrable (fun y => g (a + (x + y))) (gaussianReal 0 (.mk (s ^ 2) (sq_nonneg _))) := fun x => by
      rw [← mp, integrable_map_measure (by fun_prop) (by fun_prop)]
      refine (t.int (a + x) s).congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [Function.comp]; congr 1; ring
    rw [← integral_sub (ii x) (ii y), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B₁ * |x - y|) (Filter.Eventually.of_forall fun z => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    refine (t.lip0 _ _).trans_eq ?_
    congr 2; ring

theorem gau_shift (a a' s : ℝ) : |∫ z, g (a + s * z) ∂gau - ∫ z, g (a' + s * z) ∂gau| ≤ B₁ * |a - a'| := by
  rw [← integral_sub (t.int a s) (t.int a' s), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B₁ * |a - a'|) (Filter.Eventually.of_forall fun z => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  refine (t.lip0 _ _).trans_eq ?_
  congr 2; ring

theorem gau_spread (x s : ℝ) : |∫ z, g (x + s * z) ∂gau - g x| ≤ B₂ * s ^ 2 := by
  have i2 : Integrable (fun z : ℝ => z ^ 2) gau := integrable_growth (by fun_prop) (K := 1) (n := 2) fun z => by
    rw [abs_of_nonneg (sq_nonneg z), one_mul, ← sq_abs]; gcongr; linarith
  have i1 : Integrable (fun z : ℝ => z) gau := integrable_growth (by fun_prop) (K := 1) (n := 1) fun z => by rw [one_mul, pow_one]; linarith
  have z1 : ∫ z : ℝ, z ∂gau = 0 := by have := gau_neg fun z => z; rw [integral_neg] at this; linarith
  have e : ∫ z, g (x + s * z) ∂gau - g x = ∫ z, (g (x + s * z) - g x - g1 x * (x + s * z - x)) ∂gau := by
    have e1 : (fun z => g (x + s * z) - g x - g1 x * (x + s * z - x)) = fun z => (g (x + s * z) - g x) - (g1 x * s) * z := by ext z; ring
    have i3 : Integrable (fun z => g (x + s * z) - g x) gau := (t.int x s).sub (integrable_const _)
    rw [e1, integral_sub i3 (i1.const_mul _), integral_sub (t.int x s) (integrable_const _), integral_const_mul, z1]
    simp
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((i2.const_mul (B₂ * s ^ 2))) (Filter.Eventually.of_forall fun z => ?_)).trans_eq (by rw [integral_const_mul, gau_sq, mul_one])
  rw [Real.norm_eq_abs]
  refine (taylor_quad t.d1 t.d2 t.b2 x (x + s * z)).trans_eq ?_
  ring

/-- a normal mean is Lipschitz in the mean and in the variance -/
theorem gau_lip (a a' : ℝ) {V V' : ℝ} (hV : 0 ≤ V) (hV' : 0 ≤ V') :
    |∫ z, g (a + √V * z) ∂gau - ∫ z, g (a' + √V' * z) ∂gau| ≤ B₁ * |a - a'| + B₂ * |V - V'| := by
  have key : ∀ (a : ℝ) {V V' : ℝ}, 0 ≤ V → V ≤ V' → |∫ z, g (a + √V' * z) ∂gau - ∫ z, g (a + √V * z) ∂gau| ≤ B₂ * (V' - V) := by
    intro a V V' h0 h1
    have h2 : 0 ≤ V' - V := by linarith
    have c := t.conv a √(V' - V) √V
    rw [Real.sq_sqrt h0, Real.sq_sqrt h2, sub_add_cancel] at c
    have b := fun w : ℝ => t.gau_spread (a + √V * w) √(V' - V)
    rw [Real.sq_sqrt h2] at b
    have mi : Integrable (fun w => ∫ z, g (a + √V * w + √(V' - V) * z) ∂gau) gau := by
      have mc : AEStronglyMeasurable (fun w => ∫ z, g (a + √V * w + √(V' - V) * z) ∂gau) gau := by
        refine (StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => g (a + √V * p.1 + √(V' - V) * p.2)) ?_).aestronglyMeasurable
        exact Continuous.stronglyMeasurable (by have := t.cont; fun_prop)
      refine ((t.int a √V).norm.add (integrable_const (B₂ * (V' - V)))).mono' mc (Filter.Eventually.of_forall fun w => ?_)
      have := abs_add_le (g (a + √V * w)) (∫ z, g (a + √V * w + √(V' - V) * z) ∂gau - g (a + √V * w))
      rw [add_sub_cancel] at this
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
      linarith [b w]
    rw [← c, ← integral_sub mi (t.int a √V), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B₂ * (V' - V)) (Filter.Eventually.of_forall fun w => ?_)).trans (by simp)
    exact b w
  have h1 := t.gau_shift a a' √V
  have h2 : |∫ z, g (a' + √V * z) ∂gau - ∫ z, g (a' + √V' * z) ∂gau| ≤ B₂ * |V - V'| := by
    rcases le_total V V' with h | h
    · rw [abs_sub_comm, abs_sub_comm V, abs_of_nonneg (by linarith : 0 ≤ V' - V)]; exact key a' hV h
    · rw [abs_of_nonneg (by linarith : 0 ≤ V - V')]; exact key a' hV' h
  have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
  rwa [sub_add_sub_cancel] at h3

end Tame
end Last.Sc
