module

public import FixedProof.LastTools.SmallBall

@[expose] public section

/-!
# Positivity of a small ball (Lemma 23), main statement
-/

open Finset MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace LastTools

lemma exists_level (m : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ l : ℝ, 1 ≤ l ∧ 2 * Real.exp (-(l * ε ^ 2 / 2)) ≤ (√(1 + l * C))⁻¹ ^ m := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  set b : ℝ := ε ^ 2 / 2 with hb
  have hb0 : 0 < b := by positivity
  set D : ℝ := (1 + C) / b with hD
  have hD0 : 0 < D := by positivity
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, x ^ m * Real.exp (-x) < (2 * D ^ m)⁻¹ :=
    h.eventually (gt_mem_nhds (by positivity))
  obtain ⟨x, hx, hxb⟩ := (h1.and (Filter.eventually_ge_atTop b)).exists
  have hl : 1 ≤ x / b := (one_le_div hb0).2 hxb
  refine ⟨x / b, hl, ?_⟩
  have e : x / b * ε ^ 2 / 2 = x := by rw [hb]; field_simp
  have hx0 : 0 < x := hb0.trans_le hxb
  have h2 : √(1 + x / b * C) ≤ x * D := by
    have h3 : 1 ≤ 1 + x / b * C := by nlinarith [mul_nonneg (by linarith : 0 ≤ x / b) hC]
    calc √(1 + x / b * C) ≤ 1 + x / b * C := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
      _ ≤ x / b * (1 + C) := by linarith
      _ = x * D := by rw [hD]; ring
  have h3 : 0 < √(1 + x / b * C) := Real.sqrt_pos.2 (by positivity)
  rw [e, inv_pow, le_inv_comm₀ (by positivity) (by positivity)]
  refine (pow_le_pow_left₀ h3.le h2 m).trans ?_
  rw [← one_div, lt_div_iff₀ (by positivity)] at hx
  rw [← one_div, le_div_iff₀ (by positivity), mul_pow]
  linarith

section

variable {κ : Type*} [Fintype κ]

end

/-- **Lemma 23** (positivity of a small ball). There are `c, τ₀ > 0`, depending on the dimension, on `C` and on `ε`, such that
for independent finitely valued centred vectors `Y i` with `|Y i| ≤ τ ≤ τ₀` and `∑ Cov (Y i) ≤ C`, the sum lies in the
ball of radius `ε` with probability at least `c`. -/
theorem small_ball_pos (κ : Type*) [Fintype κ] {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ c τ₀ : ℝ, 0 < c ∧ 0 < τ₀ ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
      [∀ i, Fintype (Ω i)] {p : ∀ i, Ω i → ℝ} (_ : IsProb p) (Y : ∀ i, Ω i → κ → ℝ)
      (_ : ∀ i j, cmean (p i) (fun a => Y i a j) = 0) {τ : ℝ} (_ : 0 ≤ τ) (_ : τ ≤ τ₀)
      (_ : ∀ i a, ∑ j, Y i a j ^ 2 ≤ τ ^ 2)
      (_ : ∀ t : κ → ℝ, ∑ i, cmean (p i) (fun a => (∑ j, t j * Y i a j) ^ 2) ≤ C * ∑ j, t j ^ 2),
      c ≤ imean p (fun ω => if ∑ j, (∑ i, Y i (ω i) j) ^ 2 ≤ ε ^ 2 then 1 else 0) := by
  obtain ⟨l, hl1, hl⟩ := exists_level (Fintype.card κ) hC hε
  have hl0 : 0 < l := by linarith
  set F : ℝ := (√(1 + l * C))⁻¹ ^ Fintype.card κ with hF
  have hF0 : 0 < F := by
    have : 0 < √(1 + l * C) := Real.sqrt_pos.2 (by positivity)
    positivity
  set I4 : ℝ := ∫ g : κ → ℝ, (∑ j, g j ^ 2) ^ 2 ∂gvec κ with hI4
  have hI0 : 0 ≤ I4 := integral_nonneg fun g => sq_nonneg _
  set K : ℝ := C * (1 + 4 * l ^ 2 * I4) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨F / 4, min 1 (F / (4 * (K + 1))), by positivity, by positivity, ?_⟩
  intro ι _ _ Ω _ p hp Y hY τ hτ0 hτ hYτ hcov
  have hτ1 : τ ≤ 1 := hτ.trans (min_le_left _ _)
  have hτK : τ * K ≤ F / 4 := by
    have h1 := hτ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set s : (κ → ℝ) → ℝ := fun g => ∑ j, g j ^ 2 with hs
  have hs0 : ∀ g, 0 ≤ s g := fun g => sum_nonneg fun _ _ => sq_nonneg _
  set a : (κ → ℝ) → ∀ i, Ω i → ℝ := fun g i x => ∑ j, (√l * g j) * Y i x j with ha
  set Q : (κ → ℝ) → ℝ := fun g => ∑ i, cmean (p i) (fun x => a g i x ^ 2) with hQ
  set S : (∀ i, Ω i) → κ → ℝ := fun ω j => ∑ i, Y i (ω i) j with hS
  set ch : (κ → ℝ) → ℂ := fun g => ∑ ω : ∀ i, Ω i, ((∏ i, p i (ω i) : ℝ) : ℂ) *
    Complex.exp ((∑ i, a g i (ω i) : ℝ) * Complex.I) with hch
  have hsl : ∀ g, ∑ j, (√l * g j) ^ 2 = l * s g := fun g => by
    simp only [hs, mul_pow, Real.sq_sqrt hl0.le, mul_sum]
  have hQle : ∀ g, Q g ≤ C * (l * s g) := fun g => by
    rw [← hsl]; exact hcov fun j => √l * g j
  have hQ0 : ∀ g, 0 ≤ Q g := fun g => sum_nonneg fun i _ => sum_nonneg fun x _ =>
    mul_nonneg (hp.nonneg i x) (sq_nonneg _)
  -- pointwise error
  have herr : ∀ g, ‖ch g - (Real.exp (-(Q g / 2)) : ℂ)‖ ≤ τ * C * (1 + 4 * l ^ 2 * s g ^ 2) := by
    intro g
    set r : ℝ := l * s g with hr
    have hr0 : 0 ≤ r := mul_nonneg hl0.le (hs0 g)
    have h1 := charFun_close hp (a := a g) (T := τ * √r) (Q := Q g) (fun i => ?_) (fun i x => ?_) rfl
    · refine h1.trans ?_
      have hq := Real.sq_sqrt hr0
      have hq0 := Real.sqrt_nonneg r
      set u := √r with hu
      have h2 : τ ^ 2 ≤ τ := by nlinarith
      calc 4 * (τ * u) * Q g + (τ * u) ^ 2 * Q g = (4 * τ * u + τ ^ 2 * r) * Q g := by
            rw [← hq]; ring
        _ ≤ (4 * τ * u + τ * r) * (C * r) := by
            have := hQle g
            have := hQ0 g
            gcongr
        _ = τ * C * ((4 * u + r) * r) := by ring
        _ ≤ τ * C * (1 + 4 * r ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hτ0 hC)
            nlinarith [mul_nonneg hr0 (sq_nonneg (u - 1)), sq_nonneg (r - 1)]
        _ = _ := by rw [hr]; ring
    · have : cmean (p i) (a g i) = ∑ j, (√l * g j) * cmean (p i) (fun x => Y i x j) := by
        simp only [ha, cmean, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
      rw [this]; simp [hY]
    · refine Real.abs_le_sqrt (x := a g i x) (y := (τ * √r) ^ 2) ?_ |>.trans_eq
        (Real.sqrt_sq (by positivity))
      refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
      rw [hsl, mul_pow, Real.sq_sqrt hr0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hYτ i x) hr0
  -- continuity
  have hac : ∀ i x, Continuous fun g => a g i x := fun i x => by
    simp only [ha]; fun_prop
  have hchc : Continuous ch := by
    simp only [hch]
    refine continuous_finsetSum _ fun ω _ => continuous_const.mul (Complex.continuous_exp.comp ?_)
    exact (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun i _ => hac i _)).mul
      continuous_const
  have hQc : Continuous Q := by
    simp only [hQ, cmean]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun x _ =>
      continuous_const.mul ((hac i x).pow 2)
  have hexpi : Integrable (fun g => Real.exp (-(Q g / 2))) (gvec κ) := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [hQ0 g]
  have hosc : ∀ t : ℝ, ‖Complex.exp (t * Complex.I)‖ ≤ 1 := fun t =>
    (Complex.norm_exp_ofReal_mul_I t).le
  have hterm : ∀ ω : ∀ i, Ω i, Integrable (fun g => ((∏ i, p i (ω i) : ℝ) : ℂ) *
      Complex.exp ((∑ i, a g i (ω i) : ℝ) * Complex.I)) (gvec κ) := fun ω => by
    refine Integrable.const_mul ((integrable_const (1 : ℝ)).mono'
      (Continuous.aestronglyMeasurable (Complex.continuous_exp.comp ?_))
      (Filter.Eventually.of_forall fun g => hosc _)) _
    exact (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun i _ => hac i _)).mul
      continuous_const
  have hchi : Integrable ch (gvec κ) := integrable_finsetSum _ fun ω _ => hterm ω
  -- the mean of the Gaussian weight
  have hL : ∫ g, ch g ∂gvec κ =
      ((imean p fun ω => Real.exp (-(l * ∑ j, S ω j ^ 2) / 2) : ℝ) : ℂ) := by
    simp only [hch]
    rw [integral_finsetSum _ fun ω _ => hterm ω, imean, Complex.ofReal_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [integral_const_mul, Complex.ofReal_mul]
    congr 1
    have e : ∀ g : κ → ℝ, ∑ i, a g i (ω i) = ∑ j, g j * (√l * S ω j) := fun g => by
      simp only [ha, hS, mul_sum]
      rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    simp only [e]
    rw [gvec_char]
    congr 3
    simp only [mul_pow, Real.sq_sqrt hl0.le, ← mul_sum]; ring
  have hI : Integrable (fun g => τ * C * (1 + 4 * l ^ 2 * s g ^ 2)) (gvec κ) :=
    ((integrable_const (1 : ℝ)).add (integrable_gvec_pow4.const_mul (4 * l ^ 2))).const_mul _
  have hdiff : ‖∫ g, ch g ∂gvec κ - ((∫ g, Real.exp (-(Q g / 2)) ∂gvec κ : ℝ) : ℂ)‖ ≤ τ * K := by
    have hexpc : Integrable (fun g => ((Real.exp (-(Q g / 2)) : ℝ) : ℂ)) (gvec κ) := hexpi.ofReal
    rw [← integral_complex_ofReal, ← integral_sub hchi hexpc]
    refine (norm_integral_le_of_norm_le hI (Filter.Eventually.of_forall herr)).trans_eq ?_
    rw [integral_const_mul, integral_add (integrable_const _) (integrable_gvec_pow4.const_mul _),
      integral_const_mul, ← hI4]
    simp [hK]; ring
  have hlow : F ≤ ∫ g, Real.exp (-(Q g / 2)) ∂gvec κ := by
    rw [hF, ← gvec_sq (by positivity : 0 ≤ l * C)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => (Real.exp_pos _).le) hexpi
      (Filter.Eventually.of_forall fun g => Real.exp_le_exp.2 ?_)
    have := hQle g
    change -(l * C * s g) / 2 ≤ _
    linarith
  rw [hL, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hdiff
  have hmain := (abs_le.1 hdiff).1
  have hpt : ∀ ω, Real.exp (-(l * ∑ j, S ω j ^ 2) / 2) + -Real.exp (-(l * ε ^ 2 / 2)) * 1 ≤
      if ∑ j, (∑ i, Y i (ω i) j) ^ 2 ≤ ε ^ 2 then 1 else 0 := by
    intro ω
    have hS0 : 0 ≤ ∑ j, S ω j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    split_ifs with h
    · have h1 : Real.exp (-(l * ∑ j, S ω j ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hl0.le hS0])
      linarith [Real.exp_pos (-(l * ε ^ 2 / 2))]
    · have h1 : Real.exp (-(l * ∑ j, S ω j ^ 2) / 2) ≤ Real.exp (-(l * ε ^ 2 / 2)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (not_le.1 h).le hl0.le
        change _ ≤ l * ∑ j, S ω j ^ 2 at this
        linarith
      linarith
  have h1 := imean_mono hp hpt
  rw [imean_add, imean_mul_left] at h1
  have h2 : imean p (fun _ => (1 : ℝ)) = 1 := by simp [imean, hp.sum_weight]
  rw [h2] at h1
  linarith

end LastTools
