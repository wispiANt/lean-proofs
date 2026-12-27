module

/- test functions with prescribed gradient on a cube. informal-proof.md section 6. -/
public import Kato.Principal.Tools
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal InnerProductSpace ContDiff

noncomputable section

namespace Kato.R5

variable {n : ℕ}

theorem norm_sq_integral {F : Type*} [NormedAddCommGroup F] (f : Lp F 2 (volume : Measure (E n))) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => ‖f x‖ ^ 2) (.of_forall fun x => by positivity)
    ((Lp.aestronglyMeasurable f).norm.pow 2)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← enorm_sq_eq, ENNReal.toReal_pow, toReal_eNorm]

/-- The base test function `η(y) yᵢ`. -/
theorem exists_base (n : ℕ) (i : Fin n) : ∃ ψ : E n → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    ∀ y : E n, (∀ j, 0 ≤ y j ∧ y j < 1) → ∀ j,
      fderiv ℝ ψ y (EuclideanSpace.single j 1) = if j = i then 1 else 0 := by
  let η : ContDiffBump (0 : E n) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  let L : E n →L[ℝ] ℂ := Complex.ofRealCLM ∘L EuclideanSpace.proj i
  refine ⟨fun y => (η y : ℂ) * L y, ?_, ?_, fun y hy j => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp η.contDiff).mul L.contDiff
  · exact (η.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  · have hyn : y ∈ Metric.ball (0 : E n) (n + 1) := by
      rw [mem_ball_zero_iff]
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [EuclideanSpace.norm_sq_eq]
      have : ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs, sq_abs]; nlinarith [hy i]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h : (fun y => (η y : ℂ) * L y) =ᶠ[nhds y] L := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hyn] with z hz
      rw [η.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), Complex.ofReal_one, one_mul]
    rw [h.fderiv_eq, L.fderiv]
    by_cases hj : j = i
    · subst hj; simp [L]
    · simp [L, hj, Ne.symm hj]

/-- One coordinate: gradient `eᵢ` on the cube, with norm `≤ C |Q|^{1/2}`. -/
theorem exists_coord (n : ℕ) (i : Fin n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℤ) (m : Fin n → ℤ),
    ∃ g : H1g n, (∀ᵐ x, x ∈ cube k m → ∀ j, (sys n).D g x j = if j = i then 1 else 0) ∧
      ‖(sys n).D g‖ ^ 2 ≤ C * ((2 : ℝ) ^ k) ^ n := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_base n i
  let N : E n → ℝ := fun y => ∑ j, ‖fderiv ℝ ψ y (EuclideanSpace.single j 1)‖ ^ 2
  refine ⟨∫ y, N y, integral_nonneg fun y => by positivity, fun k m => ?_⟩
  set l : ℝ := 2 ^ k with hl
  have l0 : 0 < l := zpow_pos two_pos k
  let c : E n := WithLp.toLp 2 fun j => m j * l
  let s : E n → E n := fun x => l⁻¹ • (x - c)
  have hs : ContDiff ℝ ∞ s := (contDiff_id.sub contDiff_const).const_smul _
  have hsd (x : E n) : HasFDerivAt s (l⁻¹ • ContinuousLinearMap.id ℝ (E n)) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul l⁻¹
  let f : E n → ℂ := fun x => (l : ℂ) * ψ (s x)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (h1.comp hs)
  let e : E n ≃ₜ E n := (Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero l⁻¹ (inv_ne_zero l0.ne'))
  have hc : HasCompactSupport f := (h2.comp_homeomorph e).mul_left
  have hfd (x : E n) (j : Fin n) : fderiv ℝ f x (EuclideanSpace.single j 1) =
      fderiv ℝ ψ (s x) (EuclideanSpace.single j 1) := by
    have h4 := (((h1.differentiable (by simp)) (s x)).hasFDerivAt.comp x (hsd x)).const_mul (l : ℂ)
    have h5 : fderiv ℝ f x = _ := h4.fderiv
    rw [h5]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
    rw [mul_inv_cancel_left₀ (by exact_mod_cast l0.ne')]
  have hfL : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  obtain ⟨G, hG1, hG2⟩ := W.exists_weak_of_contDiff (hf.of_le (by simp)) hc hfL.coeFn_toLp
  obtain ⟨g, -, hg⟩ := exists_sys hG1
  refine ⟨g, ?_, ?_⟩
  · rw [hg]
    filter_upwards [hG2] with x hx hxQ j
    rw [hx, hfd]
    refine h3 _ (fun j => ?_) j
    have h6 := (mem_cube_iff.1 hxQ) j
    have h7 : s x j = l⁻¹ * (x j - m j * l) := by simp [s, c]
    rw [h7, inv_mul_eq_div, le_div_iff₀ l0, div_lt_iff₀ l0]
    constructor <;> nlinarith
  · rw [hg]
    have h8 : ‖G‖ ^ 2 = ∫ x, N (l⁻¹ • (x - c)) := by
      rw [norm_sq_integral]
      refine integral_congr_ae (hG2.mono fun x hx => ?_)
      simp only [N]
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by rw [hx, hfd]
    rw [h8, integral_sub_right_eq_self (fun x => N (l⁻¹ • x)) c, Measure.integral_comp_smul]
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    rw [inv_pow, inv_inv, abs_of_pos (by positivity), mul_comm]

/-- The test function `g` with `∇g = w` on `cube k m`. -/
theorem exists_test (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ) (m : Fin n → ℤ)
    (w : EuclideanSpace ℂ (Fin n)), ‖w‖ = 1 →
    ∃ g : H1g n, (∀ᵐ x, x ∈ cube k m → (sys n).D g x = w) ∧
      ‖(sys n).D g‖ ^ 2 ≤ C * ((2 : ℝ) ^ k) ^ n := by
  choose C hC0 hC using exists_coord n
  refine ⟨(∑ i, √(C i)) ^ 2 + 1, by positivity, fun k m w hw => ?_⟩
  choose g hg1 hg2 using fun i => hC i k m
  have l0 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  refine ⟨∑ i, w i • g i, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_smul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => w i • (sys n).D (g i),
      ae_all_iff.2 fun i => Lp.coeFn_smul (w i) ((sys n).D (g i)), ae_all_iff.2 hg1]
      with x h1 h2 h3 hx
    rw [h1, Finset.sum_apply]
    ext j
    simp only [h2, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, h3 _ hx,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · have h : ‖(sys n).D (∑ i, w i • g i)‖ ≤ (∑ i, √(C i)) * √(((2 : ℝ) ^ k) ^ n) := by
      rw [map_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul, norm_smul]
      have h1 : ‖w i‖ ≤ 1 := hw ▸ PiLp.norm_apply_le w i
      refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ?_
      rw [← Real.sqrt_mul (hC0 i)]
      exact Real.le_sqrt_of_sq_le (hg2 i)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    gcongr
    linarith

end Kato.R5
