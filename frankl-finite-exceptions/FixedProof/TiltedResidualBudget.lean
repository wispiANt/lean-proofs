module

public import FixedProof.ClippedObservables
public import FixedProof.ErrorBudget
public import FixedProof.Corollary59Numerics

@[expose] public section

namespace Nonlinear

open Last

noncomputable def tiltChargeScale (r : ℕ) (A e M₄ V : ℝ) : ℝ :=
  max 1 (max (1000 * A ^ 3)
    (max (120 * (r : ℝ) ^ 2 * A / e)
      (Real.sqrt (16 * (M₄ + 64 * LastTools.momC (4 : ℝ) * V ^ 4)))))

/-- A bounded likelihood changes a quadratic charge by the fourth
moment scale of the clipped residual. -/
theorem tilted_likelihood_scale {n r : ℕ} {e h V S : ℝ} {φ : Fin n → ℝ}
    (he : 0 < e) (hh : 0 ≤ h) (hS : 0 ≤ S) (hV : 0 ≤ V)
    (hφ : √(normSq φ) ≤ 2 * V * S) :
    √(tiltVariance r (2 * (r : ℝ) * h) e φ) ≤
      (120 * (r : ℝ) ^ 2 * V / e) * (h * S) := by
  let K := 10 * (r : ℝ) * (2 * (r : ℝ) * h) / e
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have eq : tiltVariance r (2 * (r : ℝ) * h) e φ = 5 * K ^ 2 * normSq φ := by
    rfl
  rw [eq, Real.sqrt_mul (by positivity : 0 ≤ 5 * K ^ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5),
    Real.sqrt_sq K0]
  calc
    _ ≤ 3 * K * (2 * V * S) := by
      apply mul_le_mul _ hφ (Real.sqrt_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3) |>.mpr (by norm_num)) K0
    _ = _ := by dsimp [K]; ring

set_option maxHeartbeats 800000 in
/-- The use of a contrast instead of a single Gaussian changes the
constant term in Lemma 58(b) from one to one minus kappa. -/
theorem score_comparison_contrast_bound {r : ℕ} {C κ V U J G E D : ℝ}
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    scoreComparisonError r C (1 - κ) V U J G E D ≤
      scoreComparisonError r C 1 V U J G E D := by
  have h : 0 ≤ 1 - κ := sub_nonneg.mpr hκ'
  have h' : 1 - κ ≤ 1 := by linarith
  have hs : (1 - κ) ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ h h' 2
  unfold scoreComparisonError
  simp only [abs_of_nonneg h, abs_one, Nat.cast_ofNat]
  have he : 2 * (1 - κ) ^ 2 * E ≤ 2 * (1 : ℝ) ^ 2 * E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hE
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (add_le_add he (le_refl _))) (Real.sqrt_nonneg _)))
      (Nat.cast_nonneg r))
    (mul_le_mul_of_nonneg_right h' hD)

end Nonlinear

namespace Nonlinear

/-- Absorb the two transports using the uniform fourth moment, the
bounded-tilt score gap and the likelihood scale. -/
theorem absorb_tilted_charge_error {P S h K C D G J L : ℝ}
    (hP : 0 < P) (hS : 1 ≤ S) (hh : 0 ≤ h) (hhS : h * S ≤ 1)
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (gap : G ≤ (K * ((1 + h * S ^ 2) / P)) ^ 4)
    (fourth : J ≤ K * (S / P) ^ 2) (likelihood : L ≤ K * (h * S)) (hL1 : L ^ 2 ≤ 1) :
    P * (C * (√(√G) * √(√(1 + L ^ 2) * J) + √G) + D * (L * J)) ≤
      (10 * C * (2 * K) ^ 2 + D * K ^ 2) * ((1 + h * S ^ 2) * (S / P)) := by
  let B := 1 + h * S ^ 2
  have S0 : 0 ≤ S := by linarith
  have K0 : 0 ≤ K := by linarith
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have H : √(√G) ≤ K * (B / P) := by
    have x := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt gap)
    have a0 : 0 ≤ K * (B / P) := by positivity
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq a0] at x
    exact x
  have G' : √G = (√(√G)) ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have R : √(√(1 + L ^ 2) * J) ≤ 2 * K * S / P := by
    have h1 : √(1 + L ^ 2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    apply (Real.sqrt_le_left (by positivity)).mpr
    have e := mul_le_mul h1 fourth hJ (show (0 : ℝ) ≤ 2 by norm_num)
    have k : 2 * K ≤ (2 * K) ^ 2 := by nlinarith only [hK, sq_nonneg (K - 1)]
    have b := mul_le_mul_of_nonneg_right k (sq_nonneg (S / P))
    have eq : (2 * K) ^ 2 * (S / P) ^ 2 = (2 * K * S / P) ^ 2 := by ring
    rw [eq] at b
    exact e.trans (by linarith only [b])
  have H' : √(√G) ≤ (2 * K) * (1 + √h * S + h * S ^ 2) / P := by
    apply H.trans
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hP]
    dsimp [B]
    nlinarith only [mul_nonneg K0 (mul_nonneg (Real.sqrt_nonneg h) S0), mul_nonneg K0 (mul_nonneg hh (sq_nonneg S)), K0]
  have a := recentering_budget hP hS hh hhS (show 0 ≤ 2 * K by positivity)
    (Real.sqrt_nonneg (√G)) H' R
  have b := likelihood_budget hP S0 hh K0 hL hJ (by simpa only [mul_assoc] using likelihood) fourth
  nth_rw 2 [G']
  rw [mul_add]
  rw [mul_left_comm P C, mul_left_comm P D]
  refine (add_le_add (mul_le_mul_of_nonneg_left a hC) (mul_le_mul_of_nonneg_left b hD)).trans ?_
  have hb : 0 ≤ D * K ^ 2 * (S / P) := by positivity
  nlinarith only [hb]

end Nonlinear
