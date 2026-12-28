module

public import Joined.LastTools.GaussInt
public import Joined.LastTools.SteinPair

@[expose] public section

open Finset MeasureTheory
open LastTools

namespace WindowCompare

variable {Ω : Type*} {s : Finset Ω} {p W W' V : Ω → ℝ} {lam : ℝ}

private theorem rotateControlled (h : ExPair s p W W' V lam) {g1 g2 : ℝ → ℝ}
    (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hL : ∀ x y, |g2 x - g2 y| ≤ 1 * |x - y|)
    {σ T D : ℝ}
    (hT : ∑ ω ∈ s, p ω * |W ω - W' ω| ^ 3 ≤ 2 * lam * T)
    (hD : ∀ a t : ℝ, |a| ≤ 1 →
      |∑ ω ∈ s, p ω * ((V ω - σ ^ 2) * g2 (a * W ω + t))| ≤ D)
    {a b : ℝ} (ha1 : |a| ≤ 1) (hb1 : |b| ≤ 1) (z : ℝ) :
    ‖∑ ω ∈ s, p ω * (-b * (W ω * g1 (a * W ω + b * σ * z)) +
      a * b * σ ^ 2 * g2 (a * W ω + b * σ * z))‖ ≤ T / 2 + D := by
  let B : ℝ := 1
  have hB : 0 ≤ B := zero_le_one
  have hf : ∀ x, HasDerivAt (fun w => g1 (a * w + b * σ * z)) (a * g2 (a * x + b * σ * z)) x := by
    intro x
    have h1 : HasDerivAt (fun w => a * w + b * σ * z) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const (b * σ * z)
    have := (hg1 (a * x + b * σ * z)).comp x h1
    exact this.congr_deriv (mul_comm _ _)
  have hLip : ∀ x y, |a * g2 (a * x + b * σ * z) - a * g2 (a * y + b * σ * z)| ≤ B * |x - y| := by
    intro x y
    rw [← mul_sub, abs_mul]
    have h1 := hL (a * x + b * σ * z) (a * y + b * σ * z)
    rw [show a * x + b * σ * z - (a * y + b * σ * z) = a * (x - y) by ring, abs_mul] at h1
    have h2 : B * (|a| * |x - y|) ≤ B * |x - y| := by
      have hh := mul_le_mul_of_nonneg_right ha1 (abs_nonneg (x - y))
      rw [one_mul] at hh
      exact mul_le_mul_of_nonneg_left hh hB
    have h3 := mul_le_mul ha1 ((show _ ≤ B * (|a| * |x - y|) from h1).trans h2)
      (abs_nonneg _) zero_le_one
    rwa [one_mul] at h3
  have h1 := h.smooth hf hLip hB hT
  have e : ∑ ω ∈ s, p ω * (-b * (W ω * g1 (a * W ω + b * σ * z)) +
      a * b * σ ^ 2 * g2 (a * W ω + b * σ * z)) =
      -b * (∑ ω ∈ s, p ω * (W ω * g1 (a * W ω + b * σ * z)) -
        ∑ ω ∈ s, p ω * (V ω * (a * g2 (a * W ω + b * σ * z)))) -
      (a * b) * ∑ ω ∈ s, p ω * ((V ω - σ ^ 2) * g2 (a * W ω + b * σ * z)) := by
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  rw [e, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg]
  have h5 := mul_le_mul hb1 h1 (abs_nonneg _) zero_le_one
  have hab : |a * b| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have h6 := mul_le_mul hab (hD a (b * σ * z) ha1) (abs_nonneg _) zero_le_one
  dsimp [B] at h5
  linarith

/-- Gaussian interpolation with a signed quadratic variation bound.
Adapted from an earlier interpolation argument on this problem. -/
theorem normal_from_exchange (h : ExPair s p W W' V lam) {g g1 g2 : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hg2 : Continuous g2) (hB : ∀ x, |g2 x| ≤ 1)
    (hL : ∀ x y, |g2 x - g2 y| ≤ 1 * |x - y|) {σ T D : ℝ}
    (hT0 : 0 ≤ T) (hD0 : 0 ≤ D)
    (hT : ∑ ω ∈ s, p ω * |W ω - W' ω| ^ 3 ≤ 2 * lam * T)
    (hD : ∀ a t : ℝ, |a| ≤ 1 →
      |∑ ω ∈ s, p ω * ((V ω - σ ^ 2) * g2 (a * W ω + t))| ≤ D) :
    |∑ ω ∈ s, p ω * g (W ω) - ∫ z, g (σ * z) ∂gau| ≤ 1.6 * (T / 2 + D) := by
  have hc1 : Continuous g1 := continuous_iff_continuousAt.2 fun x => (hg1 x).continuousAt
  have hK : (0 : ℝ) ≤ 1 := zero_le_one
  have b2 (x : ℝ) : |g2 x| ≤ (1 : ℝ) * (1 + |x|)^0 := by simpa using hB x
  have b1 := growth_of_deriv hg1 hK b2
  have hK10 : 0 ≤ |g1 0| + 1 := by positivity
  set G : ℝ → ℝ := fun t => ∑ ω ∈ s, p ω *
    ∫ z, g (Real.cos t * W ω + Real.sin t * σ * z) ∂gau with hG
  have hG' : ∀ t, HasDerivAt G (∑ ω ∈ s, p ω *
      ∫ z, g1 (Real.cos t * W ω + Real.sin t * σ * z) *
        (-Real.sin t * W ω + Real.cos t * σ * z) ∂gau) t := fun t =>
    HasDerivAt.fun_sum fun ω _ => (hasDerivAt_interp hg hc1 hK10 b1 (W ω) σ t).const_mul (p ω)
  have hbd : ∀ t, |∑ ω ∈ s, p ω *
      ∫ z, g1 (Real.cos t * W ω + Real.sin t * σ * z) *
        (-Real.sin t * W ω + Real.cos t * σ * z) ∂gau| ≤
        T / 2 + D := by
    intro t
    set a := Real.cos t with ha
    set b := Real.sin t with hb
    have ha1 : |a| ≤ 1 := Real.abs_cos_le_one t
    have hb1 : |b| ≤ 1 := Real.abs_sin_le_one t
    have e1 : ∀ w, Integrable (fun z => -b * (w * g1 (a * w + b * σ * z)) +
          a * b * σ ^ 2 * g2 (a * w + b * σ * z)) gau ∧
        ∫ z, g1 (a * w + b * σ * z) * (-b * w + a * σ * z) ∂gau =
        ∫ z, (-b * (w * g1 (a * w + b * σ * z)) + a * b * σ ^ 2 * g2 (a * w + b * σ * z)) ∂gau := by
      intro w
      have := gau_ibp_affine hg1 hg2 hK b2 (a * w) (b * σ) (-b * w) (a * σ)
      have e : ∀ z, -b * w * g1 (a * w + b * σ * z) + a * σ * (b * σ) * g2 (a * w + b * σ * z) =
          -b * (w * g1 (a * w + b * σ * z)) + a * b * σ ^ 2 * g2 (a * w + b * σ * z) :=
        fun z => by ring
      simpa only [e] using this
    rw [sum_congr rfl fun ω _ => by rw [(e1 (W ω)).2, ← integral_const_mul],
      ← integral_finsetSum _ fun ω _ => (e1 (W ω)).1.const_mul _]
    have ptw := rotateControlled h hg1 hL hT hD ha1 hb1
    simpa using norm_integral_le_of_norm_le (integrable_const (μ := gau) (T / 2 + D))
      (Filter.Eventually.of_forall ptw)
  have h0 : G 0 = ∑ ω ∈ s, p ω * g (W ω) := by simp [hG]
  have h1 : G (Real.pi / 2) = ∫ z, g (σ * z) ∂gau := by
    simp only [hG, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, one_mul]
    rw [← sum_mul, h.sum_one, one_mul]
  set E : ℝ := T / 2 + D with hE
  have hE0 : 0 ≤ E := by positivity
  have hmv := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hG' t).hasDerivWithinAt) (fun t _ => hbd t) (Set.mem_univ (Real.pi / 2))
    (Set.mem_univ 0)
  rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg,
    abs_of_pos (by positivity : 0 < Real.pi / 2)] at hmv
  refine hmv.trans ?_
  have := Real.pi_lt_d2
  nlinarith

end WindowCompare
