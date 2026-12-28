module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Joined.Long.StopChoice

@[expose] public section

/-! The cutoffs of §33.5: `χ` is one on `[-1,1]` and zero off `[-2,2]`, `β` is one on
`[-1/2,1/2]` and zero off `[-3/4,3/4]`. The outer cutoff is `β / d` with the Gaussian mass `d`. -/

open Finset Filter Window WindowRanks MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ContDiff

namespace WindowLong

/-- A smooth function which is one for `q |x| ≤ p - 1` and zero for `p ≤ q |x|`. -/
noncomputable def plateau (p q x : ℝ) : ℝ :=
  Real.smoothTransition (p - q * x) * Real.smoothTransition (p + q * x)

theorem plateau_mem (p q x : ℝ) : plateau p q x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem plateau_one {p q x : ℝ} (hq : 0 ≤ q) (h : q * |x| ≤ p - 1) : plateau p q x = 1 := by
  have h1 : |q * x| ≤ p - 1 := by rwa [abs_mul, abs_of_nonneg hq]
  obtain ⟨h2, h3⟩ := abs_le.mp h1
  unfold plateau
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem plateau_zero {p q x : ℝ} (hq : 0 ≤ q) (h : p ≤ q * |x|) : plateau p q x = 0 := by
  have h1 : p ≤ |q * x| := by rwa [abs_mul, abs_of_nonneg hq]
  unfold plateau
  rcases le_abs.mp h1 with h2 | h2
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := p + q * x) (by linarith), mul_zero]

theorem plateau_smooth (p q : ℝ) : ContDiff ℝ ∞ (plateau p q) := by
  unfold plateau
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem plateau_support {p q : ℝ} (hq : 0 < q) : HasCompactSupport (plateau p q) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(p / q)) (b := p / q)) fun x hx => ?_
  refine plateau_zero hq.le ?_
  by_contra h
  rw [not_le, mul_comm, ← lt_div_iff₀ hq] at h
  exact hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩

/-- Three derivatives of a plateau, with one bound. -/
theorem plateau_bounds {p q : ℝ} (hq : 0 < q) : ∃ (A : ℝ) (f₁ f₂ f₃ : ℝ → ℝ), 1 ≤ A ∧ ∀ x,
    HasDerivAt (plateau p q) (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x ∧
      |f₁ x| ≤ A ∧ |f₂ x| ≤ A ∧ |f₃ x| ≤ A := by
  have h0 := plateau_smooth p q
  have s0 := plateau_support (p := p) hq
  have step {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (s : HasCompactSupport f) :
      ContDiff ℝ ∞ (deriv f) ∧ HasCompactSupport (deriv f) ∧ (∀ x, HasDerivAt f (deriv f x) x) ∧
        ∃ B, ∀ x, |deriv f x| ≤ B := by
    have h' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp h).2
    exact ⟨h', s.deriv, fun x => ((contDiff_infty_iff_deriv.mp h).1 x).hasDerivAt,
      s.deriv.exists_bound_of_continuous h'.continuous⟩
  obtain ⟨h1, s1, d1, B1, b1⟩ := step h0 s0
  obtain ⟨h2, s2, d2, B2, b2⟩ := step h1 s1
  obtain ⟨-, -, d3, B3, b3⟩ := step h2 s2
  refine ⟨1 + |B1| + |B2| + |B3|, _, _, _, by linarith [abs_nonneg B1, abs_nonneg B2, abs_nonneg B3],
    fun x => ⟨d1 x, d2 x, d3 x, ?_, ?_, ?_⟩⟩
  · linarith [b1 x, le_abs_self B1, abs_nonneg B2, abs_nonneg B3]
  · linarith [b2 x, le_abs_self B2, abs_nonneg B1, abs_nonneg B3]
  · linarith [b3 x, le_abs_self B3, abs_nonneg B1, abs_nonneg B2]

theorem lipschitz_of_bound {f f' : ℝ → ℝ} {A : ℝ} (h : ∀ x, HasDerivAt f (f' x) x)
    (hA : ∀ x, |f' x| ≤ A) (x y : ℝ) : |f x - f y| ≤ A * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (s := Set.univ)
    (fun z _ => (h z).hasDerivWithinAt) (fun z _ => hA z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  exact this

/-- The Gaussian mass is at least `1 - 16 τ²` for `|x| ≤ 3/4`. -/
theorem localLimit_low {χ : ℝ → ℝ} (hc : Continuous χ) (h01 : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (h1 : ∀ x, |x| ≤ 1 → χ x = 1) {a₀ τ x : ℝ} (ha : a₀ ∈ Set.Icc (0:ℝ) 1) (hx : |x| ≤ 3/4) :
    1 - 16 * τ^2 ≤ localLimit χ a₀ τ x := by
  have hy : |(1 - a₀) * x| ≤ 3/4 := by
    rw [abs_mul, abs_of_nonneg (by linarith [ha.2])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha.1])).trans hx
  have hpt (t : ℝ) : 1 - 16 * t^2 ≤ χ ((1 - a₀) * x + t) := by
    by_cases ht : |t| ≤ 1/4
    · rw [h1 _ ((abs_add_le _ _).trans (by linarith))]
      nlinarith only [sq_nonneg t]
    · have h2 : (1/4)^2 ≤ |t|^2 := pow_le_pow_left₀ (by norm_num) (not_le.mp ht).le 2
      rw [sq_abs] at h2
      linarith [(h01 ((1 - a₀) * x + t)).1]
  have hsq : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have e : (fun z : ℝ => 1 - 16 * (τ * z)^2) = fun z => 1 - 16 * τ^2 * z^2 := by funext z; ring
  have hi1 : Integrable (fun z : ℝ => 1 - 16 * (τ * z)^2) (gaussianReal 0 1) := by
    rw [e]; exact (integrable_const 1).sub (hsq.const_mul _)
  have hi2 : Integrable (fun z : ℝ => χ ((1 - a₀) * x + τ * z)) (gaussianReal 0 1) := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(h01 ((1 - a₀) * x + τ * z)).1], (h01 _).2⟩
  have hvar : ∫ z, z^2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h
    simpa using h
  have h := integral_mono hi1 hi2 fun z => hpt (τ * z)
  refine le_trans (le_of_eq ?_) h
  rw [e, integral_sub (integrable_const 1) (hsq.const_mul _), integral_const_mul, hvar]
  simp

theorem localLimit_le {χ : ℝ → ℝ} (h01 : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) (a₀ τ x : ℝ) :
    localLimit χ a₀ τ x ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := 1)
    (f := fun z => χ ((1 - a₀) * x + τ * z)) (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(h01 ((1 - a₀) * x + τ * z)).1], (h01 _).2⟩)
  have h2 := (le_abs_self _).trans h
  simpa [localLimit, gaussianMean] using h2

theorem localLimit_lip {χ : ℝ → ℝ} (hc : Continuous χ) (h01 : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) {A : ℝ}
    (hA : 0 ≤ A) (hl : ∀ x y, |χ x - χ y| ≤ A * |x - y|) {a₀ : ℝ} (ha : a₀ ∈ Set.Icc (0:ℝ) 1)
    (τ x y : ℝ) : |localLimit χ a₀ τ x - localLimit χ a₀ τ y| ≤ A * |x - y| := by
  have hi (x : ℝ) : Integrable (fun z : ℝ => χ ((1 - a₀) * x + τ * z)) (gaussianReal 0 1) := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(h01 ((1 - a₀) * x + τ * z)).1], (h01 _).2⟩
  unfold localLimit gaussianMean
  rw [← integral_sub (hi x) (hi y)]
  have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := A * |x - y|)
    (f := fun z => χ ((1 - a₀) * x + τ * z) - χ ((1 - a₀) * y + τ * z))
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rw [show (1 - a₀) * x + τ * z - ((1 - a₀) * y + τ * z) = (1 - a₀) * (x - y) by ring, abs_mul,
        abs_of_nonneg (by linarith [ha.2] : 0 ≤ 1 - a₀)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha.1]))
  simpa using h

/-- The bounds of `β / d`, if `d ≥ 1/2` on the support of `β`. -/
theorem localReciprocal_bounds {β d : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (h01 : ∀ x, β x ∈ Set.Icc (0:ℝ) 1)
    (hz : ∀ x, 3/4 < |x| → β x = 0) (hβ : ∀ x y, |β x - β y| ≤ A * |x - y|)
    (hd : ∀ x y, |d x - d y| ≤ A * |x - y|) (hlow : ∀ x, |x| ≤ 3/4 → 1/2 ≤ d x) :
    (∀ x, |localReciprocal β d x| ≤ 2) ∧
      ∀ x y, |localReciprocal β d x - localReciprocal β d y| ≤ 6 * A * |x - y| := by
  have hval (x : ℝ) (hx : β x ≠ 0) : localReciprocal β d x = β x / d x ∧ 1/2 ≤ d x := by
    refine ⟨if_neg hx, hlow x ?_⟩
    by_contra h; exact hx (hz x (not_le.mp h))
  have hle (x : ℝ) (hx : β x ≠ 0) : |β x / d x| ≤ 2 * |β x| := by
    have h := (hval x hx).2
    rw [abs_div, abs_of_pos (by linarith : 0 < d x), div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (β x))]
  have hzero (x : ℝ) (hx : β x = 0) : localReciprocal β d x = 0 := if_pos hx
  have hone (x y : ℝ) (hx : β x ≠ 0) (hy : β y = 0) :
      |localReciprocal β d x - localReciprocal β d y| ≤ 6 * A * |x - y| := by
    rw [(hval x hx).1, hzero y hy, sub_zero]
    have h1 := hβ x y
    rw [hy, sub_zero] at h1
    have h2 := hle x hx
    nlinarith only [h1, h2, mul_nonneg hA (abs_nonneg (x - y))]
  constructor
  · intro x
    by_cases hx : β x = 0
    · rw [hzero x hx, abs_zero]; norm_num
    · rw [(hval x hx).1]
      refine (hle x hx).trans ?_
      rw [abs_of_nonneg (h01 x).1]; linarith [(h01 x).2]
  · intro x y
    by_cases hx : β x = 0 <;> by_cases hy : β y = 0
    · rw [hzero x hx, hzero y hy, sub_zero, abs_zero]; positivity
    · rw [abs_sub_comm, abs_sub_comm x y]; exact hone y x hy hx
    · exact hone x y hx hy
    · obtain ⟨e1, d1⟩ := hval x hx
      obtain ⟨e2, d2⟩ := hval y hy
      rw [e1, e2]
      have p1 : 0 < d x := by linarith
      have p2 : 0 < d y := by linarith
      have e : β x / d x - β y / d y = (β x - β y) / d x + β y * ((d y - d x) / (d x * d y)) := by
        field_simp; ring
      rw [e]
      have k1 : |(β x - β y) / d x| ≤ 2 * (A * |x - y|) := by
        rw [abs_div, abs_of_pos p1, div_le_iff₀ p1]
        nlinarith only [hβ x y, mul_nonneg hA (abs_nonneg (x - y)), d1,
          mul_le_mul_of_nonneg_left d1 (mul_nonneg hA (abs_nonneg (x - y)))]
      have k2 : |(d y - d x) / (d x * d y)| ≤ 4 * (A * |x - y|) := by
        have h3 : 1/4 ≤ d x * d y := by nlinarith only [d1, d2]
        rw [abs_div, abs_of_pos (mul_pos p1 p2), div_le_iff₀ (mul_pos p1 p2)]
        have h4 := hd y x
        rw [abs_sub_comm y x] at h4
        nlinarith only [h4, mul_le_mul_of_nonneg_left h3 (mul_nonneg hA (abs_nonneg (x - y)))]
      have k3 : |β y * ((d y - d x) / (d x * d y))| ≤ 4 * (A * |x - y|) := by
        rw [abs_mul, abs_of_nonneg (h01 y).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (h01 y).2).trans k2
      exact (abs_add_le _ _).trans (by linarith)

/-- The two cutoffs with one constant. -/
theorem cutoff_choice : ∃ (χ χ' β : ℝ → ℝ) (A : ℝ), 1 ≤ A ∧ SmoothCut χ A ∧
    (∀ x, HasDerivAt χ (χ' x) x) ∧ (∀ x y, |χ' x - χ' y| ≤ A * |x - y|) ∧ (∀ x, |χ' x| ≤ A) ∧
    (∀ x y, |χ x - χ y| ≤ A * |x - y|) ∧ (∀ x y, |β x - β y| ≤ A * |x - y|) ∧
    (∀ x, χ x ∈ Set.Icc (0:ℝ) 1 ∧ (χ x ≠ 0 → |x| ≤ 2)) ∧ (∀ x, |x| ≤ 1 → χ x = 1) ∧
    (∀ x, β x ∈ Set.Icc (0:ℝ) 1) ∧ (∀ x, |x| ≤ 1/2 → β x = 1) ∧ (∀ x, 3/4 < |x| → β x = 0) := by
  obtain ⟨A₁, f₁, f₂, f₃, hA₁, h⟩ := plateau_bounds (p := 2) (q := 1) one_pos
  obtain ⟨A₂, g₁, _, _, hA₂, g⟩ := plateau_bounds (p := 3) (q := 4) (by norm_num)
  have hA : 0 < A₁ + A₂ := by linarith
  have wk {x : ℝ} (hx : x ≤ A₁) : x / (A₁ + A₂) ≤ 1 := by rw [div_le_one hA]; linarith
  have wk' {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ A₁) (x) : |f x / (A₁ + A₂)| ≤ 1 := by
    rw [abs_div, abs_of_pos hA]; exact wk (hf x)
  have mono {B x y : ℝ} (hB : B ≤ A₁ + A₂) : B * |x - y| ≤ (A₁ + A₂) * |x - y| :=
    mul_le_mul_of_nonneg_right hB (abs_nonneg _)
  have lip1 (x y) := lipschitz_of_bound (fun x => (h x).1) (fun x => (h x).2.2.2.1) x y
  refine ⟨plateau 2 1, f₁, plateau 3 4, A₁ + A₂, by linarith, ⟨hA, ?_, ?_⟩, fun x => (h x).1,
    fun x y => (lipschitz_of_bound (fun x => (h x).2.1) (fun x => (h x).2.2.2.2.1) x y).trans
      (mono (by linarith)), fun x => (h x).2.2.2.1.trans (by linarith),
    fun x y => (lip1 x y).trans (mono (by linarith)),
    fun x y => (lipschitz_of_bound (fun x => (g x).1) (fun x => (g x).2.2.2.1) x y).trans
      (mono (by linarith)), fun x => ⟨plateau_mem _ _ _, fun hx => ?_⟩, fun x hx => ?_,
    plateau_mem _ _, fun x hx => ?_, fun x hx => ?_⟩
  · exact ⟨fun x => f₁ x / (A₁ + A₂), fun x => f₂ x / (A₁ + A₂), fun x => f₃ x / (A₁ + A₂),
      fun x => ⟨(h x).1.div_const _, (h x).2.1.div_const _, (h x).2.2.1.div_const _,
        wk' (fun x => (h x).2.2.2.2.1) x, wk' (fun x => (h x).2.2.2.2.2) x⟩⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hA, div_le_iff₀ hA, NNReal.coe_one,
      one_mul, mul_comm]
    exact (lip1 x y).trans (mono (by linarith))
  · by_contra h0; exact hx (plateau_zero (by norm_num) (by linarith))
  · exact plateau_one (by norm_num) (by linarith)
  · exact plateau_one (by norm_num) (by linarith)
  · exact plateau_zero (by norm_num) (by linarith)

/-- The two parameters of `limitMass`: the fraction lies in `[0,1]` and the variance is `O(S²/K)`. -/
theorem limitMass_parameters {D : CutoffExperiment} (hm : ∀ i, (D.b i).m ≤ (D.a i).n)
    {c₁ C : ℝ} {S R : ℕ → ℝ} (hD : D.Valid c₁) (hC : 0 ≤ C)
    (hrate : Rates S R fun i => ((D.b i).K : ℝ))
    (henergy : ∀ᶠ i in atTop, ∑ x, (D.coeff i x)^2 ≤ C * ((D.a i).r : ℝ) * (S i)^2) :
    ∀ᶠ i in atTop, ((D.b i).K : ℝ) / (((D.b i).m : ℝ) - (D.b i).K) ∈ Set.Icc (0:ℝ) 1 ∧
      let v := localVariance (D.b i) (innerCoeff (D.b i) (hm i) (D.coeff i))
        (outerCoeff (D.b i) (hm i) (D.coeff i)) (D.b i).P
      0 ≤ v ∧ v ≤ 4 * C * ((R i)^2 / (D.b i).K) := by
  filter_upwards [hD.size, hD.rate, henergy, hrate.one_le, hD.central.eventually_ge_atTop 1]
    with i hs hr hen hSR hK
  have hK0 : (0:ℝ) < (D.b i).K := by linarith
  obtain ⟨-, -, s3, s4⟩ := hs
  have hen' {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ((D.a i).r : ℝ) * ρ ≤ 2) :
      ρ * ∑ x, (D.coeff i x)^2 ≤ 2 * C * (S i)^2 := by
    refine (mul_le_mul_of_nonneg_left hen hρ).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hC (sq_nonneg (S i)))]
  have e1 := hen' (ρ := ((D.b i).K : ℝ) / (D.b i).m) (by positivity) hr.1.2
  have e2 := hen' (ρ := ((D.b i).g : ℝ) / (D.b i).N) (by positivity) hr.2.2
  obtain ⟨sI, sO⟩ := inner_square_le (D.b i) (hm i) (D.coeff i)
  have part {n k : ℕ} {d : Fin n → ℝ} (hs : ∑ x, (d x)^2 ≤ ∑ x, (D.coeff i x)^2)
      (he : ((k : ℝ) / n) * ∑ x, (D.coeff i x)^2 ≤ 2 * C * (S i)^2) :
      k * meanSquare d ≤ 2 * C * (S i)^2 := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hs
      (show (0:ℝ) ≤ (k:ℝ) / n by positivity)).trans he)
    unfold meanSquare; ring
  obtain ⟨v0, v1⟩ := localVariance_le (D.b i) (P := (D.b i).P) (Real.sq_sqrt hK0.le)
    (by exact_mod_cast hK0) s3 s4 (part sI e1) (part sO e2)
  refine ⟨?_, v0, v1.trans ?_⟩
  · have : 9 * ((D.b i).K : ℝ) ≤ (D.b i).m := by exact_mod_cast s3
    have hd : (0:ℝ) < ((D.b i).m : ℝ) - (D.b i).K := by linarith
    exact ⟨div_nonneg hK0.le hd.le, (div_le_one hd).mpr (by linarith)⟩
  · rw [show 2 * (2 * C * (S i)^2) / ((D.b i).K:ℝ) = 4 * C * ((S i)^2 / (D.b i).K) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [hSR.1]) hSR.2 2) hK0.le) (by positivity)

/-- **The cutoffs of `LocalRecovery`**: `β / d` for the Gaussian mass `d` has the bounds of
`Cutoffs`, and its value at zero tends to one. -/
theorem limit_cutoffs {D : CutoffExperiment} (hm : ∀ i, (D.b i).m ≤ (D.a i).n) {χ χ' β : ℝ → ℝ}
    {A c₁ C : ℝ} {S R : ℕ → ℝ} (hA : 1 ≤ A) (h1 : ∀ x, HasDerivAt χ (χ' x) x)
    (h2 : ∀ x y, |χ' x - χ' y| ≤ A * |x - y|) (h3 : ∀ x, |χ' x| ≤ A)
    (h4 : ∀ x y, |χ x - χ y| ≤ A * |x - y|) (h5 : ∀ x y, |β x - β y| ≤ A * |x - y|)
    (h6 : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) (h7 : ∀ x, |x| ≤ 1 → χ x = 1)
    (h8 : ∀ x, β x ∈ Set.Icc (0:ℝ) 1) (h9 : ∀ x, |x| ≤ 1/2 → β x = 1)
    (h10 : ∀ x, 3/4 < |x| → β x = 0) (hD : D.Valid c₁) (hC : 0 ≤ C)
    (hrate : Rates S R fun i => ((D.b i).K : ℝ))
    (henergy : ∀ᶠ i in atTop, ∑ x, (D.coeff i x)^2 ≤ C * ((D.a i).r : ℝ) * (S i)^2) :
    (∀ᶠ i in atTop, Cutoffs χ χ' (localReciprocal β (limitMass D hm χ i)) (6 * A)) ∧
      Tendsto (fun i => localReciprocal β (limitMass D hm χ i) 0) atTop (𝓝 1) := by
  have hcont : Continuous χ := continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt
  have hpar := limitMass_parameters hm hD hC hrate henergy
  have hlim : Tendsto (fun i => 64 * C * ((R i)^2 / (D.b i).K)) atTop (𝓝 0) := by
    simpa using hrate.square.const_mul (64 * C)
  have hd : ∀ᶠ i in atTop, (∀ x, |x| ≤ 3/4 →
      1 - 64 * C * ((R i)^2 / (D.b i).K) ≤ limitMass D hm χ i x) ∧
      ∀ x y, |limitMass D hm χ i x - limitMass D hm χ i y| ≤ A * |x - y| := by
    filter_upwards [hpar] with i ⟨ha, v0, v1⟩
    refine ⟨fun x hx => le_trans ?_ (localLimit_low hcont h6 h7 ha hx),
      localLimit_lip hcont h6 (by linarith) h4 ha _⟩
    rw [Real.sq_sqrt v0]; linarith
  constructor
  · filter_upwards [hd, hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
      with i ⟨hl, hlip⟩ hs
    obtain ⟨b1, b2⟩ := localReciprocal_bounds (by linarith) h8 h10 h5 hlip
      fun x hx => by linarith [hl x hx]
    refine ⟨h1, fun x y => (h2 x y).trans ?_, fun x => ?_, fun x => (h3 x).trans (by linarith),
      fun x => (b1 x).trans (by linarith), b2, fun x hx => if_pos (h10 x (by linarith))⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · rw [abs_of_nonneg (h6 x).1]; linarith [(h6 x).2]
  · have hval (i : ℕ) : localReciprocal β (limitMass D hm χ i) 0 = (limitMass D hm χ i 0)⁻¹ := by
      unfold localReciprocal
      rw [h9 0 (by norm_num), if_neg one_ne_zero, one_div]
    simp only [hval]
    have : Tendsto (fun i => limitMass D hm χ i 0) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun i =>
        1 - 64 * C * ((R i)^2 / (D.b i).K)) (h := fun _ => 1) (by simpa using hlim.const_sub 1)
        tendsto_const_nhds ?_ (Filter.Eventually.of_forall fun i => localLimit_le h6 _ _ _)
      filter_upwards [hd] with i hi using hi.1 0 (by norm_num)
    simpa using this.inv₀ one_ne_zero

end WindowLong
