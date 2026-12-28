module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Joined.G4Half.Normal
public import Joined.PriceNoiseDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Bounds for the normal distribution function
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace LastClose

open HalfBound (Phi phi phi_eq phi_pos continuous_phi hasDerivAt_phi integrable_phi Phi_sub hasDerivAt_Phi continuous_Phi strictMono_Phi tendsto_Phi_atTop tendsto_Phi_atBot Phi_pos Phi_lt_one Phi_neg Phi_zero)
open Diffuse.PriceNoise (dens dens_pos continuous_dens stdGaussian_eq_withDensity integral_stdGaussian)

/-! ## 1D normal tail and comparison bounds -/

lemma exp_neg_half_ge : (3 / 5 : ℝ) ≤ rexp (-1 / 2) := by
  have ha := Real.exp_one_lt_d9
  have hc : rexp (-1 / 2) * rexp (-1 / 2) * rexp 1 = 1 := by
    rw [← exp_add, ← exp_add]; norm_num
  have hd := exp_pos (-1 / 2 : ℝ)
  by_contra hcon; push Not at hcon; nlinarith

lemma phi_le_half (x : ℝ) : phi x ≤ 1 / 2 := by
  rw [phi_eq]
  have h1 : rexp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h2 : (4 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have h3 : (2 : ℝ) ≤ √(2 * π) := by
    calc (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      _ ≤ √(2 * π) := sqrt_le_sqrt h2
  have h4 : (√(2 * π))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h3
  calc (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2)
      ≤ (√(2 * π))⁻¹ * 1 := by gcongr
    _ ≤ 1 / 2 := by linarith

lemma phi_ge_inv_five {x : ℝ} (hx : |x| ≤ 1) : (1 / 5 : ℝ) ≤ phi x := by
  rw [phi_eq]
  have h1 : -1 / 2 ≤ -x ^ 2 / 2 := by
    have : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
    linarith
  have h2 : rexp (-1 / 2) ≤ rexp (-x ^ 2 / 2) := exp_le_exp.mpr h1
  have h3 := exp_neg_half_ge
  have h4 : 2 * π ≤ 9 := by linarith [Real.pi_lt_d2]
  have h5 : √(2 * π) ≤ 3 := by
    have : √9 = (3 : ℝ) := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [← this]; exact sqrt_le_sqrt h4
  have h6 : (1 / 3 : ℝ) ≤ (√(2 * π))⁻¹ := by
    rw [one_div]; exact inv_anti₀ (sqrt_pos.mpr (by positivity)) h5
  calc (1 / 5 : ℝ) = (1 / 3) * (3 / 5) := by norm_num
    _ ≤ (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) :=
        mul_le_mul h6 (h3.trans h2) (by norm_num) (by positivity)

lemma abs_Phi_sub_le {a b : ℝ} : |Phi b - Phi a| ≤ (1 / 2) * |b - a| := by
  rw [Phi_sub]
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg h fun x _ => (phi_pos x).le),
        abs_of_nonneg (sub_nonneg.mpr h)]
    calc ∫ x in a..b, phi x ≤ ∫ _x in a..b, (1 / 2 : ℝ) :=
          intervalIntegral.integral_mono_on h (continuous_phi.intervalIntegrable _ _)
            intervalIntegrable_const fun x _ => phi_le_half x
      _ = (1 / 2) * (b - a) := by simp [intervalIntegral.integral_const, mul_comm]
  · rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg h fun x _ => (phi_pos x).le),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    calc ∫ x in b..a, phi x ≤ ∫ _x in b..a, (1 / 2 : ℝ) :=
          intervalIntegral.integral_mono_on h (continuous_phi.intervalIntegrable _ _)
            intervalIntegrable_const fun x _ => phi_le_half x
      _ = (1 / 2) * (a - b) := by simp [intervalIntegral.integral_const, mul_comm]

lemma Phi_sub_half_ge {x : ℝ} (hx : 0 ≤ x) : (1 / 5 : ℝ) * min x 1 ≤ Phi x - 1 / 2 := by
  rw [← Phi_zero, Phi_sub]
  set y := min x 1
  have hy0 : 0 ≤ y := le_min hx zero_le_one
  have hy1 : y ≤ 1 := min_le_right _ _
  have hyx : y ≤ x := min_le_left _ _
  have h1 : ∫ t in (0 : ℝ)..y, phi t ≤ ∫ t in (0 : ℝ)..x, phi t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_phi.intervalIntegrable 0 y) (continuous_phi.intervalIntegrable y x)]
    have hnn : 0 ≤ ∫ t in y..x, phi t :=
      intervalIntegral.integral_nonneg hyx fun t _ => (phi_pos t).le
    linarith
  calc (1 / 5 : ℝ) * y = ∫ _t in (0 : ℝ)..y, (1 / 5 : ℝ) := by
        simp [intervalIntegral.integral_const, mul_comm]
    _ ≤ ∫ t in (0 : ℝ)..y, phi t :=
        intervalIntegral.integral_mono_on hy0 intervalIntegrable_const
          (continuous_phi.intervalIntegrable _ _) fun t ht =>
          phi_ge_inv_five (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    _ ≤ ∫ t in (0 : ℝ)..x, phi t := h1

/-- Mills' ratio lower bound: `phi z ≤ (z + 2) * Phi (-z)` for all `z ≥ 0`. -/
lemma phi_le_add_two_mul_Phi_neg {z : ℝ} (hz : 0 ≤ z) : phi z ≤ (z + 2) * Phi (-z) := by
  let f : ℝ → ℝ := fun u => Phi (-u) - phi u / (u + 2)
  have hf : ∀ u : ℝ, 0 ≤ u → HasDerivAt f (phi u * (-2 * u - 3) / (u + 2) ^ 2) u := by
    intro u hu
    have hpos : u + 2 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u => Phi (-u)) (-phi u) u := by
      have := (hasDerivAt_Phi (-u)).scomp u (hasDerivAt_neg u)
      exact this.congr_deriv (by simp [HalfBound.phi_neg])
    have h2 : HasDerivAt (fun u => phi u / (u + 2))
        ((-u * phi u * (u + 2) - phi u * 1) / (u + 2) ^ 2) u :=
      (hasDerivAt_phi u).div ((hasDerivAt_id u).add_const 2) hpos
    exact (h1.sub h2).congr_deriv (by field_simp; ring)
  have hanti : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro u hu; exact (hf u hu).continuousAt.continuousWithinAt
    · intro u hu; exact (hf u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hf u hu0).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (phi_pos u).le (by linarith)) (sq_nonneg _)
  have hlim_phi : Tendsto (fun u : ℝ => phi u / (u + 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ => (√(2 * π))⁻¹ / (u + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      exact div_nonneg (phi_pos u).le (by linarith)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      rw [phi_eq]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by nlinarith))
  have hlim : Tendsto f atTop (𝓝 0) := by
    simpa [f] using (tendsto_Phi_atBot.comp tendsto_neg_atTop_atBot).sub hlim_phi
  have h0 : 0 ≤ f z := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop z] with u hu
    exact hanti hz (hz.trans hu) hu
  have hz2 : 0 < z + 2 := by linarith
  have : phi z / (z + 2) ≤ Phi (-z) := by simp only [f] at h0; linarith
  rwa [div_le_iff₀ hz2, mul_comm] at this

/-- Elementary lower bound `Phi (-z) ≥ (1/9) * exp(-z²)` for all `z ≥ 0`. -/
lemma Phi_neg_ge_exp_neg_sq {z : ℝ} (hz : 0 ≤ z) : (1 / 9 : ℝ) * rexp (-z ^ 2) ≤ Phi (-z) := by
  have hsub : Phi (-z) - Phi (-(z + 1)) = ∫ u in z..(z + 1), phi u := by
    rw [Phi_neg, Phi_neg, show 1 - Phi z - (1 - Phi (z + 1)) = Phi (z + 1) - Phi z by ring,
      Phi_sub]
  have hge : phi (z + 1) ≤ Phi (-z) := by
    have h1 : phi (z + 1) ≤ ∫ u in z..(z + 1), phi u := by
      calc phi (z + 1) = ∫ _u in z..(z + 1), phi (z + 1) := by
            simp [intervalIntegral.integral_const]
        _ ≤ ∫ u in z..(z + 1), phi u :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (continuous_phi.intervalIntegrable _ _) fun u hu => by
              rw [phi_eq, phi_eq]
              refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
              nlinarith [hu.1, hu.2]
    linarith [Phi_pos (-(z + 1))]
  refine le_trans ?_ hge
  rw [phi_eq]
  have h1 : rexp (-1) * rexp (-z ^ 2) ≤ rexp (-(z + 1) ^ 2 / 2) := by
    rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg (z - 1)]
  have h2 : (1 / 3 : ℝ) ≤ rexp (-1) := by
    rw [exp_neg, one_div]; exact inv_anti₀ (exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h3 : (1 / 3 : ℝ) ≤ (√(2 * π))⁻¹ := by
    have h4 : 2 * π ≤ 9 := by linarith [Real.pi_lt_d2]
    have h5 : √(2 * π) ≤ 3 := by
      rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt h4
    rw [one_div]; exact inv_anti₀ (sqrt_pos.mpr (by positivity)) h5
  calc (1 / 9 : ℝ) * rexp (-z ^ 2) = (1 / 3) * (1 / 3) * rexp (-z ^ 2) := by ring
    _ ≤ (√(2 * π))⁻¹ * (rexp (-1) * rexp (-z ^ 2)) := by
        rw [mul_assoc]; exact mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
          (by positivity) (by positivity)
    _ ≤ (√(2 * π))⁻¹ * rexp (-(z + 1) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Key stability comparison for `Phi (-z)` when `z₁ = z(1 - s)` and `z₂ = z(1 + s)`. -/
lemma Phi_neg_diff_le {z s : ℝ} (hz : 0 < z) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsz : s * z ^ 2 ≤ 1 / 2) :
    Phi (-(z * (1 - s))) - Phi (-(z * (1 + s))) ≤ 16 * s * z * (1 + z) * Phi (-z) := by
  set z1 := z * (1 - s)
  set z2 := z * (1 + s)
  have h12 : z1 ≤ z2 := by nlinarith
  have hz1 : 0 ≤ z1 := by nlinarith
  have heq : Phi (-z1) - Phi (-z2) = ∫ u in z1..z2, phi u := by
    rw [Phi_neg, Phi_neg, show 1 - Phi z1 - (1 - Phi z2) = Phi z2 - Phi z1 by ring, Phi_sub]
  rw [heq]
  have hbound : ∀ u ∈ Icc z1 z2, phi u ≤ phi z1 := fun u hu => by
    rw [phi_eq, phi_eq]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    nlinarith [hu.1]
  have hphi1 : phi z1 ≤ 2 * phi z := by
    rw [phi_eq, phi_eq]
    have hdiff : -z1 ^ 2 / 2 ≤ -z ^ 2 / 2 + 1 / 2 := by
      have : z ^ 2 - z1 ^ 2 = s * z ^ 2 * (2 - s) := by ring
      nlinarith
    have he : rexp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.exp_one_lt_d9
      have : rexp (1 / 2 : ℝ) * rexp (1 / 2 : ℝ) = rexp 1 := by rw [← exp_add]; norm_num
      nlinarith [exp_pos (1 / 2 : ℝ)]
    calc (√(2 * π))⁻¹ * rexp (-z1 ^ 2 / 2)
        ≤ (√(2 * π))⁻¹ * rexp (-z ^ 2 / 2 + 1 / 2) := by gcongr
      _ = rexp (1 / 2) * ((√(2 * π))⁻¹ * rexp (-z ^ 2 / 2)) := by rw [exp_add]; ring
      _ ≤ 2 * ((√(2 * π))⁻¹ * rexp (-z ^ 2 / 2)) := by gcongr
  have hlen : z2 - z1 = 2 * s * z := by ring
  calc ∫ u in z1..z2, phi u
      ≤ ∫ _u in z1..z2, phi z1 :=
        intervalIntegral.integral_mono_on h12 (continuous_phi.intervalIntegrable _ _)
          intervalIntegrable_const hbound
    _ = (z2 - z1) * phi z1 := by simp [intervalIntegral.integral_const, mul_comm]
    _ = 2 * s * z * phi z1 := by rw [hlen]
    _ ≤ 2 * s * z * (2 * phi z) := mul_le_mul_of_nonneg_left hphi1 (by positivity)
    _ ≤ 2 * s * z * (2 * ((z + 2) * Phi (-z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (phi_le_add_two_mul_Phi_neg hz.le)
          (by norm_num)) (by positivity)
    _ ≤ 16 * s * z * (1 + z) * Phi (-z) := by
        have hP := Phi_pos (-z)
        have h1 : 4 * (z + 2) ≤ 16 * (1 + z) := by linarith
        have h2 : 0 ≤ s * z * Phi (-z) := by positivity
        nlinarith

end LastClose
