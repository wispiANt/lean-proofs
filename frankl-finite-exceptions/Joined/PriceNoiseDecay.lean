module

public import Joined.PriceNoiseKernel

@[expose] public section

/-! Decay of `T_c φ` as `c → 0` for `φ` orthogonal to polynomials of degree `< k`, `k = 1, 2`,
and the contraction `‖T_c φ‖ ≤ c^k ‖φ‖`. No completeness of Hermite polynomials is used:
the decay for small `c` is an explicit Gaussian integral, and repeated squaring
`‖T_c φ‖⁴ ≤ ‖φ‖² ‖T_{c²} φ‖²` removes the constant. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Diffuse.PriceNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {c : ℝ} {φ : E → ℝ}

/-- Mean zero gives order `c²`. -/
lemma T_small_one (hφ : MemLp φ 2 (stdGaussian E)) (hz : ∫ y, φ y ∂(stdGaussian E) = 0)
    (h0 : 0 ≤ c) (hc : c ≤ 1 / 2) (x : E) :
    T c φ x ^ 2 ≤ (∫ y, φ y ^ 2 ∂(stdGaussian E)) * (c ^ 2 * maj x) := by
  have hc1 : c ^ 2 < 1 := by nlinarith
  have hk := mker_memLp hc1 x
  have h1 : MemLp (fun _ : E ↦ (1 : ℝ)) 2 (stdGaussian E) := memLp_const 1
  have hφi := hφ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hki := hk.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have e : T c φ x = ∫ y, φ y * (mker c x y - 1) ∂(stdGaussian E) := by
    have i1 : Integrable (fun y ↦ φ y * mker c x y) (stdGaussian E) := hφ.integrable_mul hk
    simp only [mul_sub, mul_one]
    rw [integral_sub i1 hφi, hz, sub_zero, T_eq_mker hc1]
  have m1 : ∫ y, mker c x y ∂(stdGaussian E) = 1 := by
    have := T_eq_mker hc1 (fun _ ↦ 1) x
    rw [T_one] at this; simpa using this.symm
  have e2 : ∫ y, (mker c x y - 1) ^ 2 ∂(stdGaussian E) =
      ∫ y, mker c x y ^ 2 ∂(stdGaussian E) - 1 := by
    have e3 : ∀ y, (mker c x y - 1) ^ 2 = mker c x y ^ 2 - (2 * mker c x y - 1) := fun y ↦ by ring
    have i2 : Integrable (fun y ↦ 2 * mker c x y - 1) (stdGaussian E) :=
      (hki.const_mul 2).sub (integrable_const 1)
    simp only [e3]
    rw [integral_sub (mker_sq hc1 x).1 i2,
      integral_sub (hki.const_mul 2) (integrable_const 1), integral_const_mul, m1]
    simp; ring
  rw [e]
  refine (cs hφ (hk.sub h1)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun y ↦ sq_nonneg _)
  simp only [Pi.sub_apply]
  rw [e2]
  exact (sub_le_sub_right (mker_sq_le h0 hc x) 1).trans
    (exp_bounds h0 hc (by positivity) (sq_nonneg _)).1

/-- Mean zero and no linear part give order `c⁴`. -/
lemma T_small_two (hφ : MemLp φ 2 (stdGaussian E)) (hz : ∫ y, φ y ∂(stdGaussian E) = 0)
    (hl : ∀ v : E, ∫ y, φ y * ⟪v, y⟫ ∂(stdGaussian E) = 0)
    (h0 : 0 ≤ c) (hc : c ≤ 1 / 2) (x : E) :
    T c φ x ^ 2 ≤ (∫ y, φ y ^ 2 ∂(stdGaussian E)) * (c ^ 4 * maj x) := by
  have hc1 : c ^ 2 < 1 := by nlinarith
  have hk := mker_memLp hc1 x
  have h1 : MemLp (fun _ : E ↦ (1 : ℝ)) 2 (stdGaussian E) := memLp_const 1
  have hx := memLp_inner x
  have hφi := hφ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hki := hk.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hxi := hx.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hφx : Integrable (fun y ↦ φ y * ⟪x, y⟫) (stdGaussian E) := hφ.integrable_mul hx
  have hkx : Integrable (fun y ↦ ⟪x, y⟫ * mker c x y) (stdGaussian E) := hx.integrable_mul hk
  have e : T c φ x = ∫ y, φ y * (mker c x y - 1 - c * ⟪x, y⟫) ∂(stdGaussian E) := by
    have e1 : ∀ y, φ y * (mker c x y - 1 - c * ⟪x, y⟫) =
        φ y * mker c x y - φ y - c * (φ y * ⟪x, y⟫) := fun y ↦ by ring
    simp only [e1]
    have i1 : Integrable (fun y ↦ φ y * mker c x y) (stdGaussian E) := hφ.integrable_mul hk
    have i2 : Integrable (fun y ↦ φ y * mker c x y - φ y) (stdGaussian E) := i1.sub hφi
    rw [integral_sub i2 (hφx.const_mul c), integral_sub i1 hφi, hz, integral_const_mul, hl,
      T_eq_mker hc1]
    ring
  have m1 : ∫ y, mker c x y ∂(stdGaussian E) = 1 := by
    have := T_eq_mker hc1 (fun _ ↦ 1) x
    rw [T_one] at this; simpa using this.symm
  have m2 : ∫ y, ⟪x, y⟫ * mker c x y ∂(stdGaussian E) = c * ‖x‖ ^ 2 := by
    rw [← T_eq_mker hc1, T_inner, real_inner_self_eq_norm_sq]
  have e2 : ∫ y, (mker c x y - 1 - c * ⟪x, y⟫) ^ 2 ∂(stdGaussian E) =
      ∫ y, mker c x y ^ 2 ∂(stdGaussian E) - 1 - c ^ 2 * ‖x‖ ^ 2 := by
    have e3 : ∀ y, (mker c x y - 1 - c * ⟪x, y⟫) ^ 2 = (mker c x y ^ 2 + c ^ 2 * ⟪x, y⟫ ^ 2) -
        ((2 * mker c x y - 1) + ((2 * c) * (⟪x, y⟫ * mker c x y) - (2 * c) * ⟪x, y⟫)) :=
      fun y ↦ by ring
    have hx2 := hx.integrable_sq
    have i1 : Integrable (fun y ↦ mker c x y ^ 2 + c ^ 2 * ⟪x, y⟫ ^ 2) (stdGaussian E) :=
      (mker_sq hc1 x).1.add (hx2.const_mul _)
    have i2 : Integrable (fun y ↦ 2 * mker c x y - 1) (stdGaussian E) :=
      (hki.const_mul 2).sub (integrable_const 1)
    have i3 : Integrable (fun y ↦ (2 * c) * (⟪x, y⟫ * mker c x y) - (2 * c) * ⟪x, y⟫)
      (stdGaussian E) := (hkx.const_mul _).sub (hxi.const_mul _)
    have i4 : Integrable (fun y ↦ (2 * mker c x y - 1) +
      ((2 * c) * (⟪x, y⟫ * mker c x y) - (2 * c) * ⟪x, y⟫)) (stdGaussian E) := i2.add i3
    simp only [e3]
    rw [integral_sub i1 i4, integral_add (mker_sq hc1 x).1 (hx2.const_mul _),
      integral_add i2 i3, integral_sub (hki.const_mul 2) (integrable_const 1),
      integral_sub (hkx.const_mul _) (hxi.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, m1, m2, integral_inner, integral_inner_sq]
    simp; ring
  rw [e]
  refine (cs hφ ((hk.sub h1).sub (hx.const_mul c))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun y ↦ sq_nonneg _)
  simp only [Pi.sub_apply]
  rw [e2]
  exact (sub_le_sub_right (sub_le_sub_right (mker_sq_le h0 hc x) 1) _).trans
    (exp_bounds h0 hc (by positivity) (sq_nonneg _)).2

/-! ### Repeated squaring -/

/-- The contraction from decay at zero. -/
lemma contraction_of_decay {g : ℝ → ℝ} {N C : ℝ} {k : ℕ} (hN : 0 ≤ N) (hg : ∀ c, 0 ≤ g c)
    (hstep : ∀ c, 0 ≤ c → c < 1 → g c ^ 2 ≤ N * g (c ^ 2))
    (hsmall : ∀ c, 0 ≤ c → c ≤ 1 / 2 → g c ≤ N * (c ^ k * C)) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    g c ≤ N * c ^ k := by
  rcases hN.eq_or_lt with hN0 | hN0
  · have := hstep c h0.le h1
    rw [← hN0, zero_mul] at this ⊢
    nlinarith [hg c, sq_nonneg (g c)]
  have hiter : ∀ n : ℕ, (g c / N) ^ 2 ^ n ≤ g (c ^ 2 ^ n) / N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := hstep (c ^ 2 ^ n) (by positivity) (pow_lt_one₀ h0.le h1 (by positivity))
      rw [← pow_mul, ← pow_succ] at h2
      calc (g c / N) ^ 2 ^ (n + 1) = ((g c / N) ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ (g (c ^ 2 ^ n) / N) ^ 2 := by have := hg c; gcongr
        _ ≤ g (c ^ 2 ^ (n + 1)) / N := by
          rw [div_pow, div_le_div_iff₀ (by positivity) hN0]; nlinarith
  by_contra hcon
  push Not at hcon
  have hck : 0 < c ^ k := by positivity
  set q := g c / N / c ^ k with hq
  have hq1 : 1 < q := by
    rw [hq, one_lt_div hck, lt_div_iff₀ hN0]; linarith
  have hsm : ∀ᶠ n : ℕ in atTop, c ^ 2 ^ n ≤ 1 / 2 := by
    have h2 : Tendsto (fun n : ℕ ↦ c ^ 2 ^ n) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
    exact (h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ ↦ le_of_lt
  have hbig : Tendsto (fun n : ℕ ↦ q ^ 2 ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
  obtain ⟨n, hn1, hn2⟩ := (hsm.and (hbig.eventually (eventually_gt_atTop C))).exists
  have h2 := (hiter n).trans (div_le_div_of_nonneg_right
    (hsmall (c ^ 2 ^ n) (by positivity) hn1) hN)
  rw [mul_div_cancel_left₀ _ hN0.ne', ← pow_mul, mul_comm (2 ^ n), pow_mul] at h2
  have h3 : q ^ 2 ^ n ≤ C := by
    rw [hq, div_pow, div_le_iff₀ (by positivity)]; linarith
  linarith

/-- **First level**: mean zero. -/
theorem T_contract_one (hm : Measurable φ) (hφ : MemLp φ 2 (stdGaussian E))
    (hz : ∫ y, φ y ∂(stdGaussian E) = 0) (h0 : 0 < c) (h1 : c < 1) :
    ∫ x, T c φ x ^ 2 ∂(stdGaussian E) ≤ (∫ x, φ x ^ 2 ∂(stdGaussian E)) * c ^ 2 := by
  refine contraction_of_decay (g := fun c ↦ ∫ x, T c φ x ^ 2 ∂(stdGaussian E))
    (C := ∫ x, maj x ∂(stdGaussian E)) (integral_nonneg fun _ ↦ sq_nonneg _)
    (fun c ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun c h0 h1 ↦ T_step (by nlinarith) hm hφ) (fun c h0 h1 ↦ ?_) h0 h1
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono ((T_sq (by nlinarith) hm hφ).1.integrable_sq)
    ((integrable_maj.const_mul _).const_mul _) fun x ↦ T_small_one hφ hz h0 h1 x

/-- **Second level**: mean zero and no linear part. -/
theorem T_contract_two (hm : Measurable φ) (hφ : MemLp φ 2 (stdGaussian E))
    (hz : ∫ y, φ y ∂(stdGaussian E) = 0)
    (hl : ∀ v : E, ∫ y, φ y * ⟪v, y⟫ ∂(stdGaussian E) = 0) (h0 : 0 < c) (h1 : c < 1) :
    ∫ x, T c φ x ^ 2 ∂(stdGaussian E) ≤ (∫ x, φ x ^ 2 ∂(stdGaussian E)) * c ^ 4 := by
  refine contraction_of_decay (g := fun c ↦ ∫ x, T c φ x ^ 2 ∂(stdGaussian E))
    (C := ∫ x, maj x ∂(stdGaussian E)) (integral_nonneg fun _ ↦ sq_nonneg _)
    (fun c ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun c h0 h1 ↦ T_step (by nlinarith) hm hφ) (fun c h0 h1 ↦ ?_) h0 h1
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono ((T_sq (by nlinarith) hm hφ).1.integrable_sq)
    ((integrable_maj.const_mul _).const_mul _) fun x ↦ T_small_two hφ hz hl h0 h1 x

end Diffuse.PriceNoise
