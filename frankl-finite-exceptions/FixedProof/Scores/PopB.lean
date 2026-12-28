module

public import FixedProof.Scores.PopA
public import FixedProof.Scores.RangeB
public import FixedProof.Scores.Score43b

@[expose] public section

/-! # Proposition 47, step (ii): a bounded solution of `g + b 𝒫g = f` near `0` -/

open MeasureTheory ProbabilityTheory LastTools Finset
namespace Last.Sc

variable {f f1 f2 : ℝ → ℝ} {B₂ B₃ : ℝ}

theorem exp_int (c : ℝ) : Integrable (fun z => Real.exp (c * z)) gau ∧ ∫ z, Real.exp (c * z) ∂gau = Real.exp (c ^ 2 / 2) := by
  refine ⟨integrable_exp_mul_gaussianReal c, ?_⟩
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) c
  simpa [mgf] using this

theorem exp_abs_le (u v z θ : ℝ) (hθ : 0 ≤ θ) : Real.exp (θ * |u + v * z|) ≤ Real.exp (θ * |u|) * (Real.exp (θ * v * z) + Real.exp (-(θ * v) * z)) := by
  have h1 : θ * |u + v * z| ≤ θ * |u| + |θ * v * z| := by
    have := mul_le_mul_of_nonneg_left (abs_add_le u (v * z)) hθ
    rwa [mul_add, ← abs_of_nonneg hθ, ← abs_mul θ (v * z), abs_of_nonneg hθ, ← mul_assoc] at this
  refine (Real.exp_le_exp.2 h1).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rcases abs_cases (θ * v * z) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.exp_pos (-(θ * v) * z)]
  · rw [neg_mul]; linarith [Real.exp_pos (θ * v * z)]

theorem pop_exp {q : ℝ → ℝ} (u v : ℝ) {θ E : ℝ} (hθ : 0 ≤ θ) (hE : 0 ≤ E) (h : ∀ w, |q w| ≤ E * Real.exp (θ * |w|)) :
    |∫ z, q (u + v * z) ∂gau| ≤ E * (Real.exp (θ * |u|) * (2 * Real.exp (θ ^ 2 * v ^ 2 / 2))) := by
  obtain ⟨i1, e1⟩ := exp_int (θ * v)
  obtain ⟨i2, e2⟩ := exp_int (-(θ * v))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((i1.add i2).const_mul (Real.exp (θ * |u|))).const_mul E) (Filter.Eventually.of_forall fun z => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]; exact (h _).trans (mul_le_mul_of_nonneg_left (exp_abs_le u v z θ hθ) hE)
  · rw [integral_const_mul, integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add i1 i2, e1, e2]; ring_nf

/-- the part off `[-1, 1]` in terms of an exponential -/
theorem off_one {θ w : ℝ} (hθ : 1 ≤ θ) (hw : 1 ≤ |w|) : w ^ 2 ≤ 8 * (Real.exp (-(θ / 2)) * Real.exp (θ * |w|)) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := θ * |w| / 2) (by positivity)
  have h2 : Real.exp (θ * |w| / 2) ≤ Real.exp (-(θ / 2)) * Real.exp (θ * |w|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith
  have h3 : w ^ 2 ≤ (θ * |w|) ^ 2 := by
    rw [mul_pow, sq_abs]; nlinarith [sq_nonneg w, mul_nonneg (by linarith : 0 ≤ θ - 1) (by linarith : 0 ≤ θ + 1)]
  have h4 : 0 ≤ θ * |w| / 2 := by positivity
  nlinarith

/-- a truncated solution of `g + b 𝒫g = f` for even `f` with `f 0 = 0`; the constant `A` does not depend on `b`, `s`, `σ`, `k` -/
theorem trunc (B₂ B₃ : ℝ) (p2 : 0 ≤ B₂) (p3 : 0 ≤ B₃) : ∃ A : ℝ, 1 ≤ A ∧ ∀ {f f1 f2 : ℝ → ℝ}, Ev f f1 f2 B₂ B₃ → f 0 = 0 → ∀ {b s σ : ℝ}, 2 ≤ b → 0 ≤ σ → σ ≤ 1 →
    s ^ 2 + (-(1 / b) * σ) ^ 2 = σ ^ 2 → ∀ k : ℕ, ∃ g g1 g2, Smo g g1 A A A ∧ Tame g g1 g2 A A A ∧ (∀ x, |g x| ≤ A * (x ^ 2 + σ ^ 2)) ∧
      ∀ θ : ℝ, 1 ≤ θ → ∀ x, |g x + b * Pop (-(1 / b)) s g x - f x| ≤ A * ((x ^ 2 + σ ^ 2) / b ^ k + b * Real.exp (θ ^ 2 * s ^ 2 / 2 - θ / 2) * Real.exp (θ * |x|)) := by
  obtain ⟨χ, χ1, χ2, C, hc⟩ := exists_cutf
  have C1 := hc.C1
  have C0 : 0 ≤ C := by linarith
  have bc : B₂ ≤ B₂ * C := le_mul_of_one_le_right p2 C1
  have bd : B₃ ≤ B₃ * C := le_mul_of_one_le_right p3 C1
  have m0 : 0 ≤ B₂ * C := by positivity
  have m1 : 0 ≤ B₃ * C := by positivity
  refine ⟨1 + 200 * (B₂ * C + B₃ * C), by linarith, fun {f f1 f2} t h0 {b s σ} hb σ0 σ1 st k => ?_⟩
  set A : ℝ := 1 + 200 * (B₂ * C + B₃ * C) with hA
  obtain ⟨G, G1, G2, e, s1, s2⟩ := solve t h0 hb σ0 st k
  have b0 : 0 < b := by linarith
  have σ2 : σ ^ 2 ≤ 1 := by nlinarith
  have sq : ∀ x : ℝ, |x| ≤ 2 → x ^ 2 ≤ 4 := fun x hx => by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have g0 : ∀ x, |x| ≤ 2 → |G x| ≤ 15 * B₂ := fun x hx => (s1 x).trans (by nlinarith [sq x hx, mul_nonneg p2 (by linarith [sq x hx] : 0 ≤ 5 - (x ^ 2 + σ ^ 2))])
  have g1 : ∀ x, |x| ≤ 2 → |G1 x| ≤ 4 * B₂ := fun x hx => (e.le1 x).trans (by nlinarith)
  have l0 : ∀ x y, |x| ≤ 2 → |y| ≤ 2 → |G x - G y| ≤ 4 * B₂ * |x - y| := fun x y hx hy => by
    have := (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _ => (e.d1 z).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs]; exact g1 z (abs_le.2 hz)) (abs_le.1 hy) (abs_le.1 hx)
    simpa only [Real.norm_eq_abs] using this
  have l1 : ∀ x y, |x| ≤ 2 → |y| ≤ 2 → |G1 x - G1 y| ≤ 2 * B₂ * |x - y| := fun x y _ _ => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _ => (e.d2 z).hasDerivWithinAt) (fun z _ => e.b2 z) (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using this
  have χ0 : ∀ x, |χ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hc.mem x).1], (hc.mem x).2⟩
  have χ0' : ∀ x, |χ x| ≤ C := fun x => (χ0 x).trans C1
  -- products
  have pr : ∀ {u v : ℝ → ℝ} {H : ℝ}, 0 ≤ H → (∀ x, |x| ≤ 2 → |u x| ≤ H) → (∀ x, |v x| ≤ C) → (∀ x, 2 ≤ |x| → v x = 0) → ∀ x, |u x * v x| ≤ H * C := by
    intro u v H hH hu hv hz x
    rcases le_total |x| 2 with h | h
    · rw [abs_mul]; exact mul_le_mul (hu x h) (hv x) (abs_nonneg _) hH
    · rw [hz x h, mul_zero, abs_zero]; positivity
  have a1 := pr (by positivity) g1 χ0' hc.z0
  have a2 := pr (by positivity) g0 hc.b1 hc.z1
  have a3 := pr (by positivity) (fun x _ => e.b2 x) χ0' hc.z0
  have a4 := pr (by positivity) g1 hc.b1 hc.z1
  have a5 := pr (by positivity) g0 hc.b2 hc.z2
  have a6 := pr (by positivity) g0 χ0' hc.z0
  have c1 := prod_lip e.p3 (fun x _ => e.b2 x) (fun x y _ _ => e.lip x y) χ0' hc.l0 hc.z0
  have c2 := prod_lip (by positivity) g1 l1 hc.b1 hc.l1 hc.z1
  have c3 := prod_lip (by positivity) g0 l0 hc.b2 hc.l2 hc.z2
  have T : Tame (fun x => G x * χ x) (fun x => G1 x * χ x + G x * χ1 x) (fun x => (G2 x * χ x + G1 x * χ1 x) + (G1 x * χ1 x + G x * χ2 x)) A A A := by
    refine ⟨fun x => (e.d1 x).mul (hc.d1 x), fun x => ((e.d2 x).mul (hc.d1 x)).add ((e.d1 x).mul (hc.d2 x)), fun x => ?_, fun x => ?_, fun x y => ?_⟩
    · have := abs_add_le (G1 x * χ x) (G x * χ1 x)
      linarith [a1 x, a2 x]
    · have := abs_add_le (G2 x * χ x + G1 x * χ1 x) (G1 x * χ1 x + G x * χ2 x)
      have := abs_add_le (G2 x * χ x) (G1 x * χ1 x)
      have := abs_add_le (G1 x * χ1 x) (G x * χ2 x)
      linarith [a3 x, a4 x, a5 x]
    · have q := abs_nonneg (x - y)
      have h1 := c1 x y; have h2 := c2 x y; have h3 := c3 x y
      have e1 : (G2 x * χ x + G1 x * χ1 x) + (G1 x * χ1 x + G x * χ2 x) - ((G2 y * χ y + G1 y * χ1 y) + (G1 y * χ1 y + G y * χ2 y)) =
          (G2 x * χ x - G2 y * χ y) + (G1 x * χ1 x - G1 y * χ1 y) + ((G1 x * χ1 x - G1 y * χ1 y) + (G x * χ2 x - G y * χ2 y)) := by ring
      rw [e1]
      have t1 := abs_add_le ((G2 x * χ x - G2 y * χ y) + (G1 x * χ1 x - G1 y * χ1 y)) ((G1 x * χ1 x - G1 y * χ1 y) + (G x * χ2 x - G y * χ2 y))
      have t2 := abs_add_le (G2 x * χ x - G2 y * χ y) (G1 x * χ1 x - G1 y * χ1 y)
      have t3 := abs_add_le (G1 x * χ1 x - G1 y * χ1 y) (G x * χ2 x - G y * χ2 y)
      have m2 : 0 ≤ B₂ * C * |x - y| := by positivity
      have m3 : 0 ≤ B₃ * C * |x - y| := by positivity
      have : A * |x - y| = |x - y| + 200 * (B₂ * C * |x - y|) + 200 * (B₃ * C * |x - y|) := by rw [hA]; ring
      rw [this]; linarith
  have g3 : ∀ x, |G x * χ x| ≤ 3 * B₂ * (x ^ 2 + σ ^ 2) := fun x => by
    rw [abs_mul]; exact (mul_le_mul (s1 x) (χ0 x) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have A3 : 3 * B₂ ≤ A := by linarith
  have A4 : 144 * B₂ ≤ A := by linarith
  have A5 : B₂ ≤ A := by linarith
  refine ⟨_, _, _, ⟨fun x => (a6 x).trans (by linarith), T.b1, fun x y => ?_, fun x y => taylor_quad T.d1 T.d2 T.b2 x y⟩, T, fun x => (g3 x).trans (by gcongr), fun θ hθ x => ?_⟩
  · have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _ => (T.d1 z).hasDerivWithinAt) (fun z _ => T.b1 z) (Set.mem_univ x) (Set.mem_univ y)
    simpa only [Real.norm_eq_abs] using this
  -- the residual
  have θ0 : 0 ≤ θ := by linarith
  have q1 : ∀ w, |G w - G w * χ w| ≤ 48 * B₂ * Real.exp (-(θ / 2)) * Real.exp (θ * |w|) := fun w => by
    rcases le_total |w| 1 with h | h
    · rw [hc.one w h, mul_one, sub_self, abs_zero]; positivity
    · have w1 : 1 ≤ w ^ 2 := by rw [← sq_abs]; nlinarith
      have := off_one hθ h
      rw [show G w - G w * χ w = G w * (1 - χ w) by ring, abs_mul]
      have k1 : |1 - χ w| ≤ 1 := abs_le.2 ⟨by linarith [(hc.mem w).2], by linarith [(hc.mem w).1]⟩
      calc _ ≤ 3 * B₂ * (w ^ 2 + σ ^ 2) * 1 := mul_le_mul (s1 w) k1 (abs_nonneg _) (by positivity)
        _ ≤ 3 * B₂ * (2 * (8 * (Real.exp (-(θ / 2)) * Real.exp (θ * |w|)))) := by rw [mul_one]; gcongr; linarith
        _ = _ := by ring
  have i1 := e.int0 (-(1 / b) * x) s
  have i2 : Integrable (fun z => G (-(1 / b) * x + s * z) * χ (-(1 / b) * x + s * z)) gau := by
    refine (integrable_const (15 * B₂ * C)).mono' ?_ (Filter.Eventually.of_forall fun z => a6 _)
    have c0 := e.c0
    have c1 : Continuous χ := continuous_iff_continuousAt.2 fun x => (hc.d1 x).continuousAt
    fun_prop
  have q2 := pop_exp (-(1 / b) * x) s θ0 (by positivity) q1
  have q3 : |-(1 / b) * x| ≤ |x| := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by rw [div_le_one b0]; linarith)
  rw [integral_sub i1 i2] at q2
  have q4 : |Pop (-(1 / b)) s G x - Pop (-(1 / b)) s (fun x => G x * χ x) x| ≤ 48 * B₂ * Real.exp (-(θ / 2)) * (Real.exp (θ * |x|) * (2 * Real.exp (θ ^ 2 * s ^ 2 / 2))) := by
    refine q2.trans ?_; gcongr
  have q5 := s2 x
  have q6 := q1 x
  set W := Pop (-(1 / b)) s (fun x => G x * χ x) x
  have ex : Real.exp (θ ^ 2 * s ^ 2 / 2 - θ / 2) = Real.exp (θ ^ 2 * s ^ 2 / 2) * Real.exp (-(θ / 2)) := by rw [← Real.exp_add]; ring_nf
  have one : 1 ≤ Real.exp (θ ^ 2 * s ^ 2 / 2) := Real.one_le_exp (by positivity)
  have e1 : G x * χ x + b * W - f x = (G x + b * Pop (-(1 / b)) s G x - f x) + (-(G x - G x * χ x) + -(b * (Pop (-(1 / b)) s G x - W))) := by ring
  have t1 := abs_add_le (G x + b * Pop (-(1 / b)) s G x - f x) (-(G x - G x * χ x) + -(b * (Pop (-(1 / b)) s G x - W)))
  have t2 := abs_add_le (-(G x - G x * χ x)) (-(b * (Pop (-(1 / b)) s G x - W)))
  rw [abs_neg, abs_neg, abs_mul, abs_of_pos b0] at t2
  have q7 := mul_le_mul_of_nonneg_left q4 b0.le
  rw [e1, ex]
  set X := Real.exp (θ * |x|)
  set Y := Real.exp (-(θ / 2))
  set Z := Real.exp (θ ^ 2 * s ^ 2 / 2)
  have X0 : 0 < X := Real.exp_pos _
  have Y0 : 0 < Y := Real.exp_pos _
  have u1 : 48 * B₂ * Y * X ≤ 48 * B₂ * (b * (Z * Y) * X) := by
    have : 1 ≤ b * Z := by nlinarith
    calc _ = 48 * B₂ * (Y * X) * 1 := by ring
      _ ≤ 48 * B₂ * (Y * X) * (b * Z) := by gcongr
      _ = _ := by ring
  have u2 : 144 * B₂ * (b * (Z * Y) * X) ≤ A * (b * (Z * Y) * X) := by gcongr
  have u3 : B₂ * (x ^ 2 + σ ^ 2) / b ^ k ≤ A * ((x ^ 2 + σ ^ 2) / b ^ k) := by rw [mul_div_assoc]; gcongr
  rw [mul_add]; linarith

end Last.Sc
