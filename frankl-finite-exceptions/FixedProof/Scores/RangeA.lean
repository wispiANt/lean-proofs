module

public import FixedProof.Scores.SplitA

@[expose] public section

/-! Proposition 47, step (ii): the operator `𝒫g(x) = E g(-x/b + s ζ)` on even functions with bounded second derivative, and an approximate solution of
`g + b 𝒫g = f` by a finite sum. -/
open MeasureTheory ProbabilityTheory LastTools

namespace Last.Sc

/-- an even function with second derivative bounded by `B₂` and Lipschitz with constant `B₃` -/
structure Ev (g g1 g2 : ℝ → ℝ) (B₂ B₃ : ℝ) : Prop where
  d1 : ∀ x, HasDerivAt g (g1 x) x
  d2 : ∀ x, HasDerivAt g1 (g2 x) x
  b2 : ∀ x, |g2 x| ≤ B₂
  lip : ∀ x y, |g2 x - g2 y| ≤ B₃ * |x - y|
  even : ∀ x, g (-x) = g x

/-- `𝒫` with factor `a` (`= -1/b`) and standard deviation `s` -/
noncomputable def Pop (a s : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, g (a * x + s * z) ∂gau

variable {g g1 g2 : ℝ → ℝ} {B₂ B₃ : ℝ}

theorem lin_growth (u v z : ℝ) : 1 + |u + v * z| ≤ (1 + |u| + |v|) * (1 + |z|) := by
  have h1 := abs_add_le u (v * z)
  rw [abs_mul] at h1
  nlinarith [abs_nonneg u, abs_nonneg v, abs_nonneg z, mul_nonneg (abs_nonneg u) (abs_nonneg z)]

namespace Ev
variable (t : Ev g g1 g2 B₂ B₃)
include t

theorem p2 : 0 ≤ B₂ := (abs_nonneg _).trans (t.b2 0)
theorem p3 : 0 ≤ B₃ := by have := (abs_nonneg _).trans (t.lip 1 0); simpa using this
theorem c0 : Continuous g := continuous_iff_continuousAt.2 fun x => (t.d1 x).continuousAt
theorem c1 : Continuous g1 := continuous_iff_continuousAt.2 fun x => (t.d2 x).continuousAt
theorem c2 : Continuous g2 :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal B₃) fun x y => by rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ t.p3]; exact t.lip x y).continuous

theorem zero1 : g1 0 = 0 := by
  have h1 : HasDerivAt (fun x => g (-x)) (g1 0 * -1) 0 := by
    have := t.d1 (-0); rw [neg_zero] at this
    exact HasDerivAt.comp (0 : ℝ) (by simpa using this) (hasDerivAt_neg 0)
  have h2 := h1.unique (by simpa only [t.even] using t.d1 0)
  linarith

theorem le1 (x : ℝ) : |g1 x| ≤ B₂ * |x| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _ => (t.d2 z).hasDerivWithinAt)
    (fun z _ => t.b2 z) (Set.mem_univ 0) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, t.zero1, sub_zero] using this

theorem le0 (x : ℝ) : |g x - g 0| ≤ B₂ * x ^ 2 := by
  have := taylor_quad t.d1 t.d2 t.b2 0 x
  simpa [t.zero1] using this

theorem int0 (u v : ℝ) : Integrable (fun z => g (u + v * z)) gau := by
  have p := t.p2
  refine integrable_growth (by have := t.c0; fun_prop) (K := (|g 0| + B₂) * (1 + |u| + |v|) ^ 2) (n := 2) fun z => ?_
  rw [mul_assoc, ← mul_pow]
  have h1 := t.le0 (u + v * z)
  have h2 := abs_sub_abs_le_abs_sub (g (u + v * z)) (g 0)
  have h3 := pow_le_pow_left₀ (by positivity) (lin_growth u v z) 2
  have h4 : (1 : ℝ) ≤ (1 + |u + v * z|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg (u + v * z)])
  have h5 : (u + v * z) ^ 2 ≤ (1 + |u + v * z|) ^ 2 := by rw [← sq_abs]; gcongr; linarith
  calc |g (u + v * z)| ≤ |g 0| * 1 + B₂ * (u + v * z) ^ 2 := by linarith
    _ ≤ |g 0| * (1 + |u + v * z|) ^ 2 + B₂ * (1 + |u + v * z|) ^ 2 := by gcongr
    _ = (|g 0| + B₂) * (1 + |u + v * z|) ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem int1 (u v : ℝ) : Integrable (fun z => g1 (u + v * z)) gau := by
  have p := t.p2
  refine integrable_growth (by have := t.c1; fun_prop) (K := B₂ * (1 + |u| + |v|)) (n := 1) fun z => ?_
  rw [pow_one, mul_assoc]
  refine (t.le1 _).trans ?_
  gcongr
  linarith [lin_growth u v z]

theorem int2 (u v : ℝ) : Integrable (fun z => g2 (u + v * z)) gau :=
  (integrable_const B₂).mono' (by have := t.c2; fun_prop) (Filter.Eventually.of_forall fun _ => t.b2 _)

/-- `𝒫` keeps the class, with better constants -/
theorem pop (a s : ℝ) : Ev (Pop a s g) (fun x => a * ∫ z, g1 (a * x + s * z) ∂gau) (fun x => a * (a * ∫ z, g2 (a * x + s * z) ∂gau))
    (a ^ 2 * B₂) (|a| ^ 3 * B₃) := by
  have p := t.p2
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_, fun x => ?_⟩
  · -- first derivative, dominated on the unit ball
    have bi : Integrable (fun z : ℝ => |a| * (B₂ * ((1 + (|a| * (|x| + 1)) + |s|) * (1 + |z|)))) gau := by
      refine integrable_growth (by fun_prop) (K := |a| * (B₂ * (1 + (|a| * (|x| + 1)) + |s|))) (n := 1) fun z => ?_
      rw [abs_of_nonneg (by positivity), pow_one]; exact le_of_eq (by ring)
    have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gau) (F := fun x z => g (a * x + s * z)) (F' := fun x z => a * g1 (a * x + s * z))
      (x₀ := x) (bound := fun z => |a| * (B₂ * ((1 + (|a| * (|x| + 1)) + |s|) * (1 + |z|)))) (Metric.ball_mem_nhds x one_pos)
      (Filter.Eventually.of_forall fun y => (t.int0 (a * y) s).aestronglyMeasurable) (t.int0 (a * x) s)
      (by have := t.c1; exact Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun z y hy => ?_) bi (Filter.Eventually.of_forall fun z y _ => ?_)).2
    · rwa [integral_const_mul] at this
    · rw [Real.norm_eq_abs, abs_mul]
      have hy' : |y| ≤ |x| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hy; linarith [abs_sub_abs_le_abs_sub y x]
      gcongr
      refine (t.le1 _).trans ?_
      gcongr
      have h1 := lin_growth (a * y) s z
      rw [abs_mul] at h1
      calc |a * y + s * z| ≤ (1 + |a| * |y| + |s|) * (1 + |z|) := by linarith
        _ ≤ _ := by gcongr
    · have := (t.d1 (a * y + s * z)).comp y (((hasDerivAt_id y).const_mul a).add_const (s * z))
      exact this.congr_deriv (by ring)
  · have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gau) (F := fun x z => g1 (a * x + s * z)) (F' := fun x z => a * g2 (a * x + s * z))
      (x₀ := x) (bound := fun _ => |a| * B₂) (Metric.ball_mem_nhds x one_pos)
      (Filter.Eventually.of_forall fun y => (t.int1 (a * y) s).aestronglyMeasurable) (t.int1 (a * x) s)
      (by have := t.c2; exact Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun z y _ => ?_) (integrable_const _) (Filter.Eventually.of_forall fun z y _ => ?_)).2
    · rw [integral_const_mul] at this; exact this.const_mul a
    · rw [Real.norm_eq_abs, abs_mul]; gcongr; exact t.b2 _
    · have := (t.d2 (a * y + s * z)).comp y (((hasDerivAt_id y).const_mul a).add_const (s * z))
      exact this.congr_deriv (by ring)
  · have h1 : |∫ z, g2 (a * x + s * z) ∂gau| ≤ B₂ := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => t.b2 _)).trans (by simp)
    rw [← mul_assoc, abs_mul, abs_mul, ← sq, sq_abs]; gcongr
  · have h1 : |∫ z, g2 (a * x + s * z) ∂gau - ∫ z, g2 (a * y + s * z) ∂gau| ≤ B₃ * (|a| * |x - y|) := by
      rw [← integral_sub (t.int2 _ _) (t.int2 _ _), ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := B₃ * (|a| * |x - y|)) (Filter.Eventually.of_forall fun z => ?_)).trans (by simp)
      rw [Real.norm_eq_abs, ← abs_mul]
      refine (t.lip _ _).trans_eq ?_
      congr 2; ring
    have e : a * (a * ∫ z, g2 (a * x + s * z) ∂gau) - a * (a * ∫ z, g2 (a * y + s * z) ∂gau) =
      a * a * (∫ z, g2 (a * x + s * z) ∂gau - ∫ z, g2 (a * y + s * z) ∂gau) := by ring
    rw [e, abs_mul, abs_mul]
    calc |a| * |a| * _ ≤ |a| * |a| * (B₃ * (|a| * |x - y|)) := by gcongr
      _ = _ := by ring
  · unfold Pop
    rw [← gau_neg fun z => g (a * x + s * z)]
    congr 1; ext z
    rw [← t.even]; congr 1; ring

theorem smul (k : ℝ) : Ev (fun x => k * g x) (fun x => k * g1 x) (fun x => k * g2 x) (|k| * B₂) (|k| * B₃) :=
  ⟨fun x => (t.d1 x).const_mul k, fun x => (t.d2 x).const_mul k, fun x => by rw [abs_mul]; gcongr; exact t.b2 x,
    fun x y => by rw [← mul_sub, abs_mul, mul_assoc]; gcongr; exact t.lip x y, fun x => by rw [t.even]⟩

theorem add {f f1 f2 : ℝ → ℝ} {C₂ C₃ : ℝ} (u : Ev f f1 f2 C₂ C₃) : Ev (fun x => g x + f x) (fun x => g1 x + f1 x) (fun x => g2 x + f2 x) (B₂ + C₂) (B₃ + C₃) :=
  ⟨fun x => (t.d1 x).add (u.d1 x), fun x => (t.d2 x).add (u.d2 x), fun x => (abs_add_le _ _).trans (add_le_add (t.b2 x) (u.b2 x)),
    fun x y => by rw [add_sub_add_comm, add_mul]; exact (abs_add_le _ _).trans (add_le_add (t.lip x y) (u.lip x y)), fun x => by rw [t.even, u.even]⟩

theorem mono {C₂ C₃ : ℝ} (h : B₂ ≤ C₂) (h' : B₃ ≤ C₃) : Ev g g1 g2 C₂ C₃ :=
  ⟨t.d1, t.d2, fun x => (t.b2 x).trans h, fun x y => (t.lip x y).trans (by gcongr), t.even⟩

end Ev
end Last.Sc
