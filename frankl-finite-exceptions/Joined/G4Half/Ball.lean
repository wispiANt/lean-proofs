module

public import Mathlib.MeasureTheory.Measure.Regular
public import Joined.G4Half.Normal
public import Joined.PriceNoiseDensity

@[expose] public section

/-! A large ball in a fixed dimension has nearly the measure of a half-space at the same
distance, on the scale of `probit`. Also inner regularity in real numbers. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology

open Diffuse.PriceNoise

namespace HalfBound

lemma phi_le_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) : phi y ≤ phi x := by
  rw [phi_eq, phi_eq]
  have := sq_le_sq.2 h
  gcongr

lemma phi_le_Phi_neg {x : ℝ} (hx : 0 ≤ x) : phi (x + 1) ≤ Phi (-x) := by
  have h := Phi_sub (a := -x - 1) (b := -x)
  have h1 : ∫ _t in (-x - 1)..(-x), phi (x + 1) ≤ ∫ t in (-x - 1)..(-x), phi t := by
    refine intervalIntegral.integral_mono_on (by linarith) (by simp)
      (continuous_phi.intervalIntegrable _ _) fun t ht ↦ phi_le_of_abs_le ?_
    rw [abs_of_nonpos (by linarith [ht.2] : t ≤ 0), abs_of_nonneg (by linarith)]
    linarith [ht.1]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  have := Phi_pos (-x - 1)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma ball_tail {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
    1 - (stdGaussian E).real (Metric.closedBall 0 R) ≤ C * rexp (-a * R ^ 2) := by
  set g : E → ℝ := fun z ↦
    (2 * π) ^ (-(finrank ℝ E : ℝ) / 2) * rexp (-(1 / 2 - a) * ‖z‖ ^ 2) with hg
  have hgi : Integrable g := by
    have := (integrable_exp_quad (E := E) (b := 1 / 2 - a) (by linarith) 0).const_mul
      ((2 * π) ^ (-(finrank ℝ E : ℝ) / 2))
    simpa only [inner_zero_left, add_zero] using this
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ by simp only [hg]; positivity
  refine ⟨∫ z, g z, integral_nonneg hg0, fun R hR ↦ ?_⟩
  have hm : MeasurableSet (Metric.closedBall (0 : E) R) := Metric.isClosed_closedBall.measurableSet
  rw [← probReal_compl_eq_one_sub hm, ← integral_indicator_one hm.compl, integral_stdGaussian,
    ← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ ?_) (hgi.mul_const _)
    (Eventually.of_forall fun z ↦ ?_)
  · exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (dens_pos z).le
  · simp only
    by_cases hz : z ∈ (Metric.closedBall (0 : E) R)ᶜ
    · rw [indicator_of_mem hz]
      have hz' : R < ‖z‖ := by simpa using hz
      have : R ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
      simp only [Pi.one_apply, one_mul, dens, hg, mul_assoc, ← exp_add]
      gcongr
      nlinarith
    · rw [indicator_of_notMem hz, zero_mul]
      exact mul_nonneg (hg0 z) (exp_pos _).le

/-- A large ball has at least the measure of a half-space at distance `θ R`. -/
lemma ball_large {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R, R₀ ≤ R → Phi (θ * R) < (stdGaussian E).real (Metric.closedBall 0 R) := by
  have hθ : θ ^ 2 < 1 := by nlinarith
  obtain ⟨C, hC, hT⟩ := ball_tail (E := E) (a := (1 + θ ^ 2) / 4) (by positivity) (by linarith)
  set k := (1 - θ ^ 2) / 4 with hk
  have hk0 : 0 < k := by rw [hk]; linarith
  have hq : 0 < √(2 * π) := by positivity
  refine ⟨3 / k + C * √(2 * π) + 1, by positivity, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := by have : 0 ≤ 3 / k + C * √(2 * π) := by positivity
                         linarith
  have hR0 : 0 ≤ R := by linarith
  have hkR : 3 ≤ k * R := by
    have h2 : 3 / k ≤ R := by have : 0 ≤ C * √(2 * π) := by positivity
                              linarith
    rwa [div_le_iff₀ hk0, mul_comm] at h2
  have hCR : C * √(2 * π) < rexp R := by
    have : 0 < 3 / k := by positivity
    linarith [add_one_le_exp R]
  have h3 := phi_le_Phi_neg (mul_nonneg h0 hR0)
  rw [Phi_neg, phi_eq] at h3
  have h4 := hT R hR0
  have h5 : C * rexp (-((1 + θ ^ 2) / 4) * R ^ 2) < (√(2 * π))⁻¹ * rexp (-(θ * R + 1) ^ 2 / 2) := by
    rw [inv_mul_eq_div, lt_div_iff₀ hq]
    calc _ = C * √(2 * π) * rexp (-((1 + θ ^ 2) / 4) * R ^ 2) := by ring
      _ < rexp R * rexp (-((1 + θ ^ 2) / 4) * R ^ 2) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp]
        have h6 : 3 * R ≤ k * R * R := mul_le_mul_of_nonneg_right hkR hR0
        have h7 : k * R * R = (1 + θ ^ 2) / 4 * R ^ 2 - θ ^ 2 * R ^ 2 / 2 := by rw [hk]; ring
        nlinarith
  linarith

lemma exists_compact_lt {A : Set E} (hA : MeasurableSet A) {p : ℝ} (hp : 0 ≤ p)
    (h : p < (stdGaussian E).real A) : ∃ K ⊆ A, IsCompact K ∧ p < (stdGaussian E).real K := by
  have h1 : ENNReal.ofReal p < stdGaussian E A := by
    rwa [ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top _ _)]
  obtain ⟨K, hK, hc, hl⟩ := hA.exists_lt_isCompact h1
  exact ⟨K, hK, hc, (ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top _ _)).1 hl⟩

end HalfBound
