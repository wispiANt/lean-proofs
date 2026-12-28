module

import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Joined.G4Half.Conc
public import Joined.G4Half.NearPi
public import Joined.G4Half.SetScore
public import Joined.PriceNoiseDensity

@[expose] public section

/-! Scores are Lipschitz. A lower bound for the probability that several vectors with common part
lie in one set (step (3) in the proof of Theorem 11). -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma score_sub_le {A : Set E} (hA : MeasurableSet A) (h0 : 0 < (stdGaussian E).real A)
    (h1 : (stdGaussian E).real A < 1) {t : ℝ} (ht : 0 < t) (x y : E) :
    score A t y - score A t x ≤ (√t)⁻¹ * ‖y - x‖ := by
  have hd := fun s : ℝ ↦ hasDerivAt_V (measurable_ind hA) (ind_nonneg A) (ind_le_one A) ht
    (heat_ind_pos hA h0 ht) (heat_ind_lt_one hA h1 ht) x (y - x) s
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun t' ↦ V (ind A) t (x + t' • (y - x))) _
    (show (0 : ℝ) < 1 by norm_num)
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero, div_one] at hc
  rw [← V_eq_score hA, ← V_eq_score hA, ← hc]
  exact G_le (measurable_ind hA) (ind_nonneg A) (ind_le_one A) ht (heat_ind_pos hA h0 ht _)
    (heat_ind_lt_one hA h1 ht _) _

lemma lipschitz_score {A : Set E} (hA : MeasurableSet A) (h0 : 0 < (stdGaussian E).real A)
    (h1 : (stdGaussian E).real A < 1) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    LipschitzWith (Real.toNNReal ((√t)⁻¹ * |a|)) (fun x ↦ score A t (a • x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm x y, Real.dist_eq, mul_assoc]
  have e : ∀ x y : E, ‖a • x - a • y‖ = |a| * ‖x - y‖ := fun x y ↦ by
    rw [← smul_sub, norm_smul, norm_eq_abs]
  rw [abs_le]
  have h2 := score_sub_le hA h0 h1 ht (a • x) (a • y)
  have h3 := score_sub_le hA h0 h1 ht (a • y) (a • x)
  rw [e] at h2 h3
  rw [norm_sub_rev] at h2
  constructor <;> linarith

lemma Phi_score {A : Set E} (hA : MeasurableSet A) (h0 : 0 < (stdGaussian E).real A)
    (h1 : (stdGaussian E).real A < 1) {t : ℝ} (ht : 0 < t) (x : E) :
    Phi (score A t x) = (stdGaussian E).real {z | x + √t • z ∈ A} := by
  have h2 := heat_ind_pos hA h0 ht x
  have h3 := heat_ind_lt_one hA h1 ht x
  rw [heat_ind hA] at h2 h3
  exact Phi_probit h2 h3

/-- Exponential moments give square integrability. -/
lemma memLp_lipschitz {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) :
    MemLp F 2 (stdGaussian E) := by
  refine MemLp.mono' (g := fun x ↦ |F 0| + L * ‖x‖) ?_ hF.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  · refine (memLp_const _).add (MemLp.const_mul ?_ _)
    exact (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm
  · have h := hF.dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at h
    rw [norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (F x) (F 0)
    linarith

/-- Second moment about the mean. -/
lemma variance_lipschitz {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) :
    ∫ x, (F x - ∫ y, F y ∂(stdGaussian E)) ^ 2 ∂(stdGaussian E) ≤ 2 * rexp ((L : ℝ) ^ 2) := by
  obtain ⟨i1, l1⟩ := concentration hF 1
  obtain ⟨i2, l2⟩ := concentration hF (-1)
  have h2 := ((memLp_lipschitz hF).sub (memLp_const (∫ y, F y ∂(stdGaussian E)))).integrable_sq
  have h := integral_mono h2 (i1.add i2) fun x ↦ by
    simp only [Pi.add_apply, Pi.sub_apply]
    set a := F x - ∫ y, F y ∂(stdGaussian E)
    have h3 : |a| / 2 ≤ sinh (|a| / 2) := self_le_sinh_iff.2 (by positivity)
    rw [sinh_eq] at h3
    have h4 : (rexp (|a| / 2) - rexp (-(|a| / 2))) ^ 2 = rexp |a| + rexp (-|a|) - 2 := by
      have e1 : rexp |a| = rexp (|a| / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      have e2 : rexp (-|a|) = rexp (-(|a| / 2)) ^ 2 := by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have e3 : rexp (|a| / 2) * rexp (-(|a| / 2)) = 1 := by rw [← exp_add]; simp
      rw [e1, e2]; linear_combination -2 * e3
    have h5 : rexp |a| + rexp (-|a|) = rexp (1 * a) + rexp (-1 * a) := by
      rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> ring_nf
    rw [← h5, ← sq_abs a]
    have h6 : |a| ≤ rexp (|a| / 2) - rexp (-(|a| / 2)) := by linarith
    have h7 := pow_le_pow_left₀ (abs_nonneg a) h6 2
    linarith
  rw [integral_add' i1 i2] at h
  simp only [Pi.sub_apply] at h
  rw [one_pow, one_mul] at l1
  rw [neg_one_sq, one_mul] at l2
  linarith

/-- Chernoff bound for `Phi`. -/
lemma Phi_le_exp (v t : ℝ) (ht : 0 ≤ t) : Phi v ≤ rexp (t * v + t ^ 2 / 2) := by
  have h1 : (gaussianReal 0 1).real (Iic v) = ∫ x, (Iic v).indicator 1 x ∂(gaussianReal 0 1) :=
    (integral_indicator_one measurableSet_Iic).symm
  have h2 : Integrable (fun x : ℝ ↦ rexp (t * v) * rexp (-t * x)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal _).const_mul _
  rw [Phi, h1]
  refine (integral_mono ((integrable_const 1).indicator measurableSet_Iic) h2 fun x ↦ ?_).trans ?_
  · by_cases hx : x ∈ Iic v
    · simp only [indicator_of_mem hx]
      rw [← exp_add]
      exact one_le_exp (by have : x ≤ v := hx; nlinarith)
    · simp only [indicator_of_notMem hx]; positivity
  · rw [integral_const_mul]
    have h3 := mgf_id_gaussianReal (μ := 0) (v := 1)
    have h4 : ∫ x, rexp (-t * x) ∂(gaussianReal 0 1) = rexp (t ^ 2 / 2) := by
      have := congrFun h3 (-t)
      simp only [mgf, id] at this
      rw [this]; congr 1; simp
    rw [h4, ← exp_add]

lemma log_Phi_ge (v : ℝ) : -(v ^ 2 + 3) ≤ log (Phi v) := by
  rw [le_log_iff_exp_le (Phi_pos v)]
  have hs : √(2 * π) ≤ 3 := by
    rw [sqrt_le_left (by norm_num)]; nlinarith [pi_lt_four]
  have hs0 : 0 < √(2 * π) := by positivity
  have h3 : (3 : ℝ) ≤ rexp (3 / 2) := by
    have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num); linarith
  have key : ∀ x : ℝ, 0 ≤ x → rexp (-(x ^ 2 + 3)) ≤ Phi (-x) := by
    intro x hx
    refine le_trans ?_ (phi_le_Phi_neg hx)
    rw [phi_eq, inv_mul_eq_div, le_div_iff₀ hs0]
    calc rexp (-(x ^ 2 + 3)) * √(2 * π) ≤ rexp (-(x ^ 2 + 3)) * rexp (3 / 2) := by
          gcongr; linarith
      _ = rexp (-(x ^ 2 + 3 / 2)) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := by
          rw [exp_le_exp]; nlinarith [sq_nonneg (x - 1), sq_nonneg x]
  rcases le_total v 0 with hv | hv
  · have := key (-v) (by linarith)
    rwa [neg_neg, neg_sq] at this
  · have h1 := key 0 le_rfl
    rw [neg_zero] at h1
    refine le_trans (exp_le_exp.2 (by nlinarith [sq_nonneg v])) (h1.trans
      (strictMono_Phi.monotone hv))

/-- Mean of the logarithm. -/
lemma mean_log_ge {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {p : ℝ} (hp : 0 < p)
    (h : ∫ x, Phi (F x) ∂(stdGaussian E) = p) :
    Integrable (fun x ↦ log (Phi (F x))) (stdGaussian E) ∧
    4 * (2 * (L : ℝ) ^ 2 + 1) * log p - (4 * rexp ((L : ℝ) ^ 2) + 3) ≤
      ∫ x, log (Phi (F x)) ∂(stdGaussian E) := by
  set m := ∫ x, F x ∂(stdGaussian E) with hm
  set K := 2 * (L : ℝ) ^ 2 + 1 with hK
  have hK0 : 0 < K := by positivity
  have hF2 := memLp_lipschitz hF
  have hFm := hF.continuous
  have hS := (hF2.sub (memLp_const m)).integrable_sq
  simp only [Pi.sub_apply] at hS
  have hΦ : Continuous fun x ↦ Phi (F x) := continuous_Phi.comp hFm
  have hlogm : AEStronglyMeasurable (fun x ↦ log (Phi (F x))) (stdGaussian E) :=
    (hΦ.log fun x ↦ (Phi_pos _).ne').aestronglyMeasurable
  have hΦi : Integrable (fun x ↦ Phi (F x)) (stdGaussian E) :=
    Integrable.of_bound hΦ.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [norm_eq_abs, abs_of_pos (Phi_pos _)]; exact (Phi_lt_one _).le)
  have hp1 : p ≤ 1 := by
    rw [← h]
    have := integral_mono hΦi (integrable_const 1) fun x ↦ (Phi_lt_one (F x)).le
    simpa using this
  have hlp : log p ≤ 0 := log_nonpos hp.le hp1
  have hint : Integrable (fun x ↦ log (Phi (F x))) (stdGaussian E) := by
    refine (hF2.integrable_sq.add (integrable_const 3)).mono' hlogm (Eventually.of_forall fun x ↦ ?_)
    have h1 := log_Phi_ge (F x)
    have h2 := log_nonpos (Phi_pos (F x)).le (Phi_lt_one _).le
    rw [norm_eq_abs, abs_of_nonpos h2, Pi.add_apply]; linarith
  refine ⟨hint, ?_⟩
  have hV := variance_lipschitz hF
  rw [← hm] at hV
  have hV0 : 0 ≤ ∫ x, (F x - m) ^ 2 ∂(stdGaussian E) := integral_nonneg fun _ ↦ sq_nonneg _
  rcases le_total 0 m with h0 | h0
  · have h1 := integral_mono ((hS.neg).sub (integrable_const 3)) hint fun x ↦ by
      simp only [Pi.sub_apply, Pi.neg_apply]
      have h2 := log_Phi_ge (F x - m)
      have h3 := log_le_log (Phi_pos (F x - m)) (strictMono_Phi.monotone (sub_le_self (F x) h0))
      linarith
    rw [integral_sub' hS.neg (integrable_const 3), integral_neg'] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    have h4 : 4 * K * log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hlp
    linarith [exp_pos ((L : ℝ) ^ 2)]
  · have hpm : m ^ 2 ≤ 2 * K * -log p := by
      set t := -m / K with ht
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hK0.le
      obtain ⟨i1, l1⟩ := concentration hF t
      rw [← hm] at i1 l1
      have h1 : p ≤ rexp (t * m + t ^ 2 / 2) * rexp (t ^ 2 * (L : ℝ) ^ 2) := by
        rw [← h]
        refine (integral_mono hΦi (i1.const_mul (rexp (t * m + t ^ 2 / 2))) fun x ↦ ?_).trans ?_
        · simp only
          rw [← exp_add]
          refine (Phi_le_exp (F x) t ht0).trans (le_of_eq ?_)
          congr 1; ring
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left l1 (exp_pos _).le
      rw [← exp_add] at h1
      have h2 := log_le_log hp h1
      rw [log_exp] at h2
      have h3 : t * m + t ^ 2 / 2 + t ^ 2 * (L : ℝ) ^ 2 = -(m ^ 2 / (2 * K)) := by
        have : (L : ℝ) ^ 2 = (K - 1) / 2 := by rw [hK]; ring
        rw [this, ht]; field_simp; ring
      rw [h3] at h2
      have h4 : m ^ 2 / (2 * K) ≤ -log p := by linarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at h4
    have h1 := integral_mono (((hS.const_mul (-2)).sub (integrable_const (2 * m ^ 2 + 3)))) hint
      fun x ↦ by
        simp only [Pi.sub_apply]
        have h2 := log_Phi_ge (F x)
        nlinarith [sq_nonneg (F x - 2 * m)]
    rw [integral_sub' (hS.const_mul (-2)) (integrable_const _), integral_const_mul] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith

end HalfBound
