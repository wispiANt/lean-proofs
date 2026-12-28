module

public import FixedProof.Scores.RangeA

@[expose] public section

/-! Proposition 47, step (ii): the stationary law of `𝒫` and the approximate solution of `g + b 𝒫g = f`. -/
open Finset MeasureTheory ProbabilityTheory LastTools

namespace Last.Sc
variable {g g1 g2 : ℝ → ℝ} {B₂ B₃ : ℝ}

/-- two independent normal variables, for the even class -/
theorem Ev.conv (t : Ev g g1 g2 B₂ B₃) (s s' : ℝ) : ∫ w, (∫ z, g (s' * w + s * z) ∂gau) ∂gau = ∫ z, g (√(s ^ 2 + s' ^ 2) * z) ∂gau := by
  have gc := t.c0
  have mp : ∀ c : ℝ, gau.map (c * ·) = gaussianReal 0 (.mk (c ^ 2) (sq_nonneg _)) := fun c => by
    rw [gaussianReal_map_const_mul]; simp
  have push : ∀ (c : ℝ) (f : ℝ → ℝ), Continuous f → ∫ z, f (c * z) ∂gau = ∫ z, f z ∂gaussianReal 0 (.mk (c ^ 2) (sq_nonneg _)) := fun c f hf => by
    rw [← mp c, integral_map (by fun_prop) hf.aestronglyMeasurable]
  have e : gaussianReal 0 (.mk (√(s ^ 2 + s' ^ 2) ^ 2) (sq_nonneg _)) =
      (gaussianReal 0 (.mk (s' ^ 2) (sq_nonneg _))).conv (gaussianReal 0 (.mk (s ^ 2) (sq_nonneg _))) := by
    rw [gaussianReal_conv_gaussianReal, add_zero]
    congr 1; ext; simp only [NNReal.coe_mk, NNReal.coe_add]; rw [Real.sq_sqrt (by positivity)]; ring
  rw [push (√(s ^ 2 + s' ^ 2)) g gc, e]
  have i0 : Integrable g ((gaussianReal 0 (.mk (s' ^ 2) (sq_nonneg _))).conv (gaussianReal 0 (.mk (s ^ 2) (sq_nonneg _)))) := by
    rw [← e, ← mp, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using t.int0 0 √(s ^ 2 + s' ^ 2)
  have inner : ∀ x, ∫ y, g (x + y) ∂gaussianReal 0 (.mk (s ^ 2) (sq_nonneg _)) = Pop 1 s g x := fun x => by
    rw [← push s fun y => g (x + y)]
    · unfold Pop; simp only [one_mul]
    · fun_prop
  rw [integral_conv i0]
  simp only [inner]
  rw [← push s' _ (t.pop 1 s).c0]
  unfold Pop; simp only [one_mul]

/-- the law `N(0, σ²)` with `σ² = a² σ² + s²` is stationary for `𝒫` -/
theorem Ev.stat (t : Ev g g1 g2 B₂ B₃) {a s σ : ℝ} (hσ : 0 ≤ σ) (h : s ^ 2 + (a * σ) ^ 2 = σ ^ 2) :
    ∫ z, Pop a s g (σ * z) ∂gau = ∫ z, g (σ * z) ∂gau := by
  have := t.conv s (a * σ)
  rw [h, Real.sqrt_sq hσ] at this
  rw [← this]; unfold Pop; simp only [mul_assoc]

/-- a function of stationary mean `0` is small near `0` -/
theorem Ev.small (t : Ev g g1 g2 B₂ B₃) {σ : ℝ} (h : ∫ z, g (σ * z) ∂gau = 0) (x : ℝ) : |g x| ≤ B₂ * (x ^ 2 + σ ^ 2) := by
  have i2 : Integrable (fun z : ℝ => z ^ 2) gau := integrable_growth (by fun_prop) (K := 1) (n := 2) fun z => by
    rw [abs_of_nonneg (sq_nonneg z), one_mul, ← sq_abs]; gcongr; linarith
  have i0 : Integrable (fun z => g (σ * z)) gau := by simpa using t.int0 0 σ
  have h1 : |g 0| ≤ B₂ * σ ^ 2 := by
    have e : ∫ z, (g (σ * z) - g 0) ∂gau = -g 0 := by rw [integral_sub i0 (integrable_const _), h]; simp
    rw [← abs_neg, ← e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i2.const_mul (B₂ * σ ^ 2)) (Filter.Eventually.of_forall fun z => ?_)).trans_eq (by rw [integral_const_mul, gau_sq, mul_one])
    rw [Real.norm_eq_abs]
    exact (t.le0 _).trans_eq (by ring)
  have h2 := abs_add_le (g x - g 0) (g 0)
  rw [sub_add_cancel] at h2
  linarith [t.le0 x]

/-- the iterates of `𝒫` -/
noncomputable def it (a s : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | i + 1 => Pop a s (it a s f i)

/-- the finite sum `Σ_{i < k} (-b)^i 𝒫^i f` -/
noncomputable def par (b a s : ℝ) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range k, (-b) ^ i * it a s f i x

theorem it_ev (t : Ev g g1 g2 B₂ B₃) (a s : ℝ) (i : ℕ) : ∃ h1 h2, Ev (it a s g i) h1 h2 ((a ^ 2) ^ i * B₂) ((|a| ^ 3) ^ i * B₃) := by
  induction i with
  | zero => exact ⟨g1, g2, by simpa [it] using t⟩
  | succ i ih =>
    obtain ⟨h1, h2, h⟩ := ih
    exact ⟨_, _, (h.pop a s).mono (le_of_eq (by ring)) (le_of_eq (by ring))⟩

theorem it_mean (t : Ev g g1 g2 B₂ B₃) {a s σ : ℝ} (hσ : 0 ≤ σ) (h : s ^ 2 + (a * σ) ^ 2 = σ ^ 2) (i : ℕ) :
    ∫ z, it a s g i (σ * z) ∂gau = ∫ z, g (σ * z) ∂gau := by
  induction i with
  | zero => rfl
  | succ i ih => obtain ⟨_, _, u⟩ := it_ev t a s i; rw [← ih]; exact u.stat hσ h

theorem par_ev (t : Ev g g1 g2 B₂ B₃) {b a : ℝ} (hb : 2 ≤ b) (ha : |a| = 1 / b) (s : ℝ) (k : ℕ) :
    ∃ h1 h2, Ev (par b a s g k) h1 h2 (B₂ * (2 - 2 * (1 / b) ^ k)) (B₃ * (2 - 2 * (1 / b) ^ k)) := by
  have p2 := t.p2
  have p3 := t.p3
  have b0 : 0 < b := by linarith
  have q0 : 0 < 1 / b := by positivity
  have q1 : 1 / b ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb
  induction k with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, ?_⟩
    have : par b a s g 0 = fun _ => 0 := by ext; simp [par]
    rw [this]
    exact ⟨fun x => hasDerivAt_const x 0, fun x => hasDerivAt_const x 0, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨h1, h2, h⟩ := ih
    obtain ⟨u1, u2, u⟩ := it_ev t a s k
    have e : par b a s g (k + 1) = fun x => par b a s g k x + (-b) ^ k * it a s g k x := by ext x; unfold par; rw [sum_range_succ]
    rw [e]
    have qk : 0 < (1 / b) ^ k := by positivity
    have r1 : |(-b) ^ k| = b ^ k := by rw [abs_pow, abs_neg, abs_of_pos b0]
    have r2 : b ^ k * (a ^ 2) ^ k = (1 / b) ^ k := by rw [← mul_pow, ← sq_abs, ha]; congr 1; field_simp
    have r3 : b ^ k * (|a| ^ 3) ^ k ≤ (1 / b) ^ k := by
      rw [← mul_pow, ha]; gcongr
      rw [show b * (1 / b) ^ 3 = 1 / b * (1 / b) by field_simp]
      exact mul_le_of_le_one_left q0.le (by linarith)
    have r4 : 2 - 2 * (1 / b) ^ k + (1 / b) ^ k ≤ 2 - 2 * (1 / b) ^ (k + 1) := by
      rw [pow_succ]; nlinarith
    refine ⟨_, _, (h.add (u.smul ((-b) ^ k))).mono ?_ ?_⟩
    · rw [r1, ← mul_assoc, r2, mul_comm _ B₂, ← mul_add]; gcongr
    · rw [r1, ← mul_assoc]
      calc _ ≤ B₃ * (2 - 2 * (1 / b) ^ k) + (1 / b) ^ k * B₃ := by gcongr
        _ = B₃ * (2 - 2 * (1 / b) ^ k + (1 / b) ^ k) := by ring
        _ ≤ _ := by gcongr

theorem par_eq (t : Ev g g1 g2 B₂ B₃) {b a : ℝ} (hb : 2 ≤ b) (ha : |a| = 1 / b) (s : ℝ) (k : ℕ) (x : ℝ) :
    par b a s g k x + b * Pop a s (par b a s g k) x = g x - (-b) ^ k * it a s g k x := by
  induction k with
  | zero => simp [par, Pop, it]
  | succ k ih =>
    obtain ⟨_, _, h⟩ := par_ev t hb ha s k
    obtain ⟨_, _, u⟩ := it_ev t a s k
    have e : ∀ y, par b a s g (k + 1) y = par b a s g k y + (-b) ^ k * it a s g k y := fun y => by unfold par; rw [sum_range_succ]
    have e2 : Pop a s (par b a s g (k + 1)) x = Pop a s (par b a s g k) x + (-b) ^ k * it a s g (k + 1) x := by
      unfold Pop; simp only [e]
      rw [integral_add (h.int0 _ _) ((u.int0 _ _).const_mul _), integral_const_mul]; rfl
    rw [e, e2, pow_succ]; linear_combination ih

/-- **Step (ii) of Proposition 47, the equation `g + b 𝒫g = f`** for even `f` with `f 0 = 0`: a solution up to `B₂ (x² + σ²) / b^k`, where `σ²` is the
variance of the stationary law. It is even, `O(x² + σ²)`, and has bounds for the second derivative independent of `k`. -/
theorem solve {f f1 f2 : ℝ → ℝ} (t : Ev f f1 f2 B₂ B₃) (h0 : f 0 = 0) {b s σ : ℝ} (hb : 2 ≤ b) (hσ : 0 ≤ σ) (h : s ^ 2 + (-(1 / b) * σ) ^ 2 = σ ^ 2) (k : ℕ) :
    ∃ g g1 g2, Ev g g1 g2 (2 * B₂) (2 * B₃) ∧ (∀ x, |g x| ≤ 3 * B₂ * (x ^ 2 + σ ^ 2)) ∧
      ∀ x, |g x + b * Pop (-(1 / b)) s g x - f x| ≤ B₂ * (x ^ 2 + σ ^ 2) / b ^ k := by
  have p2 := t.p2
  have p3 := t.p3
  have b0 : 0 < b := by linarith
  have ha : |-(1 / b)| = 1 / b := by rw [abs_neg, abs_of_pos (by positivity)]
  set A := ∫ z, f (σ * z) ∂gau
  have i0 : Integrable (fun z => f (σ * z)) gau := by simpa using t.int0 0 σ
  have cst : ∀ c : ℝ, Ev (fun _ => c) (fun _ => 0) (fun _ => 0) 0 0 := fun c =>
    ⟨fun x => hasDerivAt_const x c, fun x => hasDerivAt_const x 0, by simp, by simp, by simp⟩
  -- the centred function
  have t0 : Ev (fun x => f x + -A) (fun x => f1 x + 0) (fun x => f2 x + 0) B₂ B₃ := by simpa using t.add (cst (-A))
  have m0 : ∫ z, (f (σ * z) + -A) ∂gau = 0 := by rw [integral_add i0 (integrable_const _)]; simp [A]
  have hA : |A| ≤ B₂ * σ ^ 2 := by have := t0.small m0 0; simpa [h0] using this
  obtain ⟨g1, g2, u⟩ := par_ev t0 hb ha s k
  have qk : 0 < (1 / b) ^ k := by positivity
  have sm : ∀ i x, |it (-(1 / b)) s (fun x => f x + -A) i x| ≤ ((1 / b) ^ 2) ^ i * B₂ * (x ^ 2 + σ ^ 2) := fun i x => by
    obtain ⟨_, _, v⟩ := it_ev t0 (-(1 / b)) s i
    have := v.small ((it_mean t0 hσ h i).trans m0) x
    rwa [neg_sq] at this
  have sm' : ∀ i x, |(-b) ^ i * it (-(1 / b)) s (fun x => f x + -A) i x| ≤ (1 / b) ^ i * (B₂ * (x ^ 2 + σ ^ 2)) := fun i x => by
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos b0]
    calc b ^ i * _ ≤ b ^ i * (((1 / b) ^ 2) ^ i * B₂ * (x ^ 2 + σ ^ 2)) := by gcongr; exact sm i x
      _ = (b * (1 / b) ^ 2) ^ i * (B₂ * (x ^ 2 + σ ^ 2)) := by rw [mul_pow]; ring
      _ = _ := by congr 2; field_simp
  refine ⟨fun x => par b (-(1 / b)) s (fun x => f x + -A) k x + A / (1 + b), _, _, (u.add (cst _)).mono ?_ ?_, fun x => ?_, fun x => ?_⟩
  · have := mul_nonneg p2 qk.le; linarith
  · have := mul_nonneg p3 qk.le; linarith
  · have W : 0 ≤ B₂ * (x ^ 2 + σ ^ 2) := by positivity
    have h1 : |par b (-(1 / b)) s (fun x => f x + -A) k x| ≤ 2 * (B₂ * (x ^ 2 + σ ^ 2)) := by
      unfold par
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => sm' i x).trans ?_)
      rw [← sum_mul]; gcongr
      calc ∑ i ∈ range k, (1 / b) ^ i ≤ ∑ i ∈ range k, (1 / 2 : ℝ) ^ i := by gcongr
        _ ≤ 2 := sum_geometric_two_le k
    have h2 : |A / (1 + b)| ≤ B₂ * σ ^ 2 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + b)]; exact (div_le_self (abs_nonneg _) (by linarith)).trans hA
    have h3 : 0 ≤ B₂ * x ^ 2 := by positivity
    have := abs_add_le (par b (-(1 / b)) s (fun x => f x + -A) k x) (A / (1 + b))
    linarith
  · have h1 : Pop (-(1 / b)) s (fun x => par b (-(1 / b)) s (fun x => f x + -A) k x + A / (1 + b)) x =
        Pop (-(1 / b)) s (par b (-(1 / b)) s (fun x => f x + -A) k) x + A / (1 + b) := by
      unfold Pop; rw [integral_add (u.int0 _ _) (integrable_const _)]; simp
    have h2 := par_eq t0 hb ha s k x
    have h3 : A / (1 + b) + b * (A / (1 + b)) = A := by field_simp
    dsimp only
    rw [h1, show par b (-(1 / b)) s (fun x => f x + -A) k x + A / (1 + b) + b * (Pop (-(1 / b)) s (par b (-(1 / b)) s (fun x => f x + -A) k) x + A / (1 + b)) - f x
      = -((-b) ^ k * it (-(1 / b)) s (fun x => f x + -A) k x) by linear_combination h2 + h3, abs_neg]
    refine (sm' k x).trans_eq ?_
    rw [one_div, inv_pow]; field_simp

end Last.Sc
