module

public import FixedProof.Compose.L60
public import FixedProof.CompositionTailBudget
public import FixedProof.CompositionErrorBudget

@[expose] public section

namespace Last

open Last.Sc

/-- A fixed upper bound on the scalar Gaussian coefficients in
Proposition 60 throughout its relevant interval. -/
theorem slack_gaussian_constants {r a k Q : ℝ}
    (r3 : 3 ≤ r) (a0 : 0 < a) (a12 : a ≤ 12 * r) (k0 : 0 ≤ k) (Q0 : 0 ≤ Q) :
    let d := 2 * a * (r - 1) ^ 2
    let s := 1 + 2 * d * (√((r - 2) / (r * (r - 1)) * Q)) ^ 2
    let q := d / ((r - 1) ^ 2 * s)
    let b := (r - 1) * (√s)⁻¹
    0 ≤ 2 * a + k * (2 * d + b * (2 * q)) ∧
      2 * a + k * (2 * d + b * (2 * q)) ≤
        24 * r + k * (48 * r * (r - 1) ^ 2 + 48 * r * (r - 1)) := by
  intro d s q b
  have r0 : 0 < r := by linarith
  have b0 : 0 < r - 1 := by linarith
  have s1 : 1 ≤ s := by
    dsimp [s]
    have d0 : 0 ≤ d := by dsimp [d]; positivity
    nlinarith only [mul_nonneg d0 (sq_nonneg (√((r - 2) / (r * (r - 1)) * Q)))]
  have s0 : 0 < s := by linarith
  have d0 : 0 ≤ d := by dsimp [d]; positivity
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have bN : 0 ≤ b := by dsimp [b]; positivity
  have db : d ≤ 24 * r * (r - 1) ^ 2 := by
    dsimp [d]
    linarith only [mul_le_mul_of_nonneg_right a12 (sq_nonneg (r - 1))]
  have qb : q ≤ 2 * a := by
    have re : q = 2 * a / s := by dsimp [q, d]; field_simp
    rw [re, div_le_iff₀ s0]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left s1 (show 0 ≤ 2 * a by positivity)
  have bb : b ≤ r - 1 := by
    have sq1 : 1 ≤ √s := by simpa using Real.sqrt_le_sqrt s1
    dsimp [b]
    exact mul_le_of_le_one_right b0.le (inv_le_one_of_one_le₀ sq1)
  refine ⟨by positivity, ?_⟩
  have z : b * (2 * q) ≤ (r - 1) * (48 * r) :=
    mul_le_mul bb (by linarith only [qb, a12]) (by positivity) b0.le
  have w : 2 * d + b * (2 * q) ≤ 48 * r * (r - 1) ^ 2 + 48 * r * (r - 1) := by
    linarith only [db, z, mul_comm (r - 1) (48 * r)]
  linarith only [mul_le_mul_of_nonneg_left w k0, a12]

/-- Gaussian rank-zero replacement terms on the normalized scale. -/
theorem slack_rank_replacement_budget {P S Q M₁ M₂ W z : ℝ}
    (P0 : 0 < P) (S0 : 0 ≤ S) (Q0 : 0 ≤ Q) (m1 : 0 ≤ M₁) (m2 : 0 ≤ M₂)
    (W0 : 0 ≤ W) (z0 : 0 ≤ z) (z1 : z ≤ 1) (sp : S / P ≤ z) (qz : √Q ≤ z) :
    W * (S ^ 2 / P ^ 2) *
      (2 * (M₁ / P) * √(P ^ 2 * Q) + 8 * (M₂ / P ^ 2) * (P ^ 2 * Q)) ≤
      W * (2 * M₁ + 8 * M₂) * z := by
  have Sq : √(P ^ 2 * Q) = P * √Q := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq P0.le]
  have q1 : Q ≤ 1 := by simpa only [one_pow] using (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mp (qz.trans z1)
  have sh : (S / P) ^ 2 ≤ z :=
    (pow_le_pow_left₀ (div_nonneg S0 P0.le) sp 2).trans (by nlinarith only [mul_le_of_le_one_right z0 z1])
  rw [Sq]
  calc
    _ = W * (S / P) ^ 2 * (2 * M₁ * √Q + 8 * M₂ * Q) := by field_simp <;> ring
    _ ≤ W * z * (2 * M₁ * 1 + 8 * M₂ * 1) := by
      gcongr <;> exact qz.trans z1
    _ = _ := by ring

end Last

namespace Last

open Last.Sc

set_option maxHeartbeats 1100000 in
/-- A uniform linear budget for the three finite layer errors in
Proposition 60 when the curvature scale is bounded. -/
theorem slack_layer_scale_bound {r m L : ℕ} {A S h ε U₄ G J C C₀ M₁ M₂ k a Q W z : ℝ}
    (hr : 3 ≤ r) (m0 : 0 < m) (W1 : 1 ≤ W) (S0 : 0 ≤ S)
    (h0 : 0 ≤ h) (ε0 : 0 ≤ ε) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (C0' : 0 ≤ C) (C00 : 0 ≤ C₀) (M10 : 0 ≤ M₁) (M20 : 0 ≤ M₂) (k0 : 0 ≤ k)
    (a0 : 0 < a) (a12 : a ≤ 12 * r) (Q0 : 0 ≤ Q)
    (U0 : 0 ≤ U₄) (Umax : U₄ ≤ (W * S) ^ 4)
    (G0 : 0 ≤ G) (Gmax : G ≤ (W * (1 + h * S ^ 2) / √(m : ℝ)) ^ 4)
    (J0 : 0 ≤ J) (Jmax : J ≤ (W * z) ^ 8)
    (hs2 : h * S ^ 2 ≤ 1) (hs : h * S ≤ z) (sp : S / √(m : ℝ) ≤ z)
    (ip : 2 / √(m : ℝ) ≤ z) (qz : √Q ≤ z)
    (width : (√(m : ℝ) + ((r - 1) * L : ℕ)) * ε ≤ z) :
    let F := 24 * (r : ℝ) + k * (48 * r * ((r : ℝ) - 1) ^ 2 + 48 * r * ((r : ℝ) - 1))
    slackLayerError r m L A S h ε U₄ G J C C₀ M₁ M₂ k a Q ≤
      (6 * |C * ((r : ℝ) * Comp.cst r (6 * A) + r * (6 * A)) / r| +
        24 * F * W ^ 3 + 40 * (r : ℝ) * (2 * C₀ + 16) * (2 * M₁ + 8 * M₂)) * z := by
  intro F
  let P := √(m : ℝ)
  let B := 1 + h * S ^ 2
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have P0 : 0 < P := Real.sqrt_pos.mpr (by exact_mod_cast m0)
  have eP : P ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have W0 : 0 ≤ W := by linarith
  have F0 : 0 ≤ F := by
    have rr : 0 ≤ (r : ℝ) - 1 := by linarith only [r3]
    dsimp only [F]
    positivity
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have B2 : B ≤ 2 := by dsimp [B]; linarith only [hs2]
  have b : B / P ≤ z :=
    (div_le_div_of_nonneg_right B2 P0.le).trans ip
  have Gmax' : G ≤ (W * (B / P)) ^ 4 := by simpa only [mul_div_assoc] using Gmax
  obtain ⟨D0, DF⟩ := slack_gaussian_constants r3 a0 a12 k0 Q0
  let d := slackMajorantRate r a
  let s := 1 + 2 * d * (slackPartnerScale r Q) ^ 2
  let q := d / (((r : ℝ) - 1) ^ 2 * s)
  let bt := ((r : ℝ) - 1) * (√s)⁻¹
  let D := 2 * a + k * (2 * d + bt * (2 * q))
  have Dnon : 0 ≤ D := by simpa [D, bt, q, s, d, slackMajorantRate, slackPartnerScale] using D0
  have Dmax : D ≤ F := by simpa [D, bt, q, s, d, F, slackMajorantRate, slackPartnerScale] using DF
  have u0 : √√U₄ ≤ W * S := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    apply (Real.sqrt_le_left (by positivity)).mpr
    exact Umax.trans_eq (by ring)
  have j0 : √√J ≤ (W * z) ^ 2 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    apply (Real.sqrt_le_left (by positivity)).mpr
    exact Jmax.trans_eq (by ring)
  have g0 : √G ≤ (W * (B / P)) ^ 2 :=
    (Real.sqrt_le_left (by positivity)).mpr (Gmax'.trans_eq (by ring))
  have g1 : G ≤ (W ^ 2 * (B / P) * z) ^ 2 := by
    have w := pow_le_pow_left₀ (div_nonneg B0 P0.le) b 2
    nlinarith only [Gmax', mul_le_mul_of_nonneg_left w (show 0 ≤ W ^ 4 * (B / P) ^ 2 by positivity)]
  have g2 : 2 * G + 8 * (√√J * √G) ≤ (4 * W ^ 2 * (B / P) * z) ^ 2 := by
    have q := mul_le_mul j0 g0 (Real.sqrt_nonneg _) (show 0 ≤ (W * z) ^ 2 by positivity)
    nlinarith only [g1, q, sq_nonneg (W ^ 2 * (B / P) * z)]
  have root : √(D ^ 2 * (2 * G + 8 * (√√J * √G))) ≤ 4 * F * W ^ 2 * (B / P) * z := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have u := mul_le_mul (pow_le_pow_left₀ Dnon Dmax 2) g2
      (show 0 ≤ 2 * G + 8 * (√√J * √G) by positivity) (sq_nonneg F)
    exact u.trans_eq (by ring)
  have first : √√U₄ * √(D ^ 2 * (2 * G + 8 * (√√J * √G))) ≤ 24 * F * W ^ 3 * z := by
    have ap := mul_le_mul u0 root (Real.sqrt_nonneg _) (show 0 ≤ W * S by positivity)
    have b' : S * (B / P) ≤ 2 := by
      rw [show S * (B / P) = (S / P) * B by ring]
      exact (mul_le_of_le_one_left B0 (sp.trans z1)).trans B2
    have u := mul_le_mul_of_nonneg_right b' (show 0 ≤ 4 * F * W ^ 3 * z by positivity)
    have v := mul_nonneg (show 0 ≤ F * W ^ 3 by positivity) z0
    nlinarith only [ap, u, v]
  have rr := composition_scale_budget h0 S0 P0 z0 z1 hs sp
  let c := C * ((r : ℝ) * Comp.cst r (6 * A) + r * (6 * A)) / r
  have coeff : c * (Comp.Rr S h P + (P + ((r - 1) * L : ℕ)) * ε) ≤ 6 * |c| * z := by
    have u : Comp.Rr S h P + (P + ((r - 1) * L : ℕ)) * ε ≤ 6 * z :=
      (add_le_add rr width).trans_eq (by ring)
    have hE : 0 ≤ Comp.Rr S h P + (P + ((r - 1) * L : ℕ)) * ε := by
      unfold Comp.Rr
      positivity
    have t := mul_le_mul_of_nonneg_right (le_abs_self c) hE
    have t' := mul_le_mul_of_nonneg_left u (abs_nonneg c)
    nlinarith only [t, t']
  have replacement := slack_rank_replacement_budget P0 S0 Q0 M10 M20
    (W := 40 * (r : ℝ) * (2 * C₀ + 16)) (by positivity) z0 z1 sp qz
  rw [eP] at replacement
  unfold slackLayerError
  change C * (((r : ℝ) * Comp.cst r (6 * A) + r * (6 * A)) *
    (Comp.Rr S h P + (P + ((r - 1) * L : ℕ)) * ε)) / r +
    √√U₄ * √(D ^ 2 * (2 * G + 8 * (√√J * √G))) +
    40 * (r : ℝ) * (2 * C₀ + 16) * (S ^ 2 / m) *
      (2 * (M₁ / P) * √((m : ℝ) * Q) + 8 * (M₂ / P ^ 2) * ((m : ℝ) * Q)) ≤ _
  have eq : C * (((r : ℝ) * Comp.cst r (6 * A) + r * (6 * A)) *
    (Comp.Rr S h P + (P + ((r - 1) * L : ℕ)) * ε)) / r =
      c * (Comp.Rr S h P + (P + ((r - 1) * L : ℕ)) * ε) := by dsimp [c]; ring
  rw [eq, eP]
  nlinarith only [coeff, first, replacement]

end Last
