module

public import FixedProof.Exchange.PrefixGeometry

@[expose] public section

/-! Numerical choices for the log-free integrality estimates. -/

open scoped Classical

namespace Exchange

noncomputable def sizeConstant (r : ℝ) : ℝ := 40 * r^2

noncomputable def errorConstant (r : ℝ) : ℝ :=
  r^2 * (24576 + 3264 * sizeConstant r) + 12 * (sizeConstant r)^2

theorem row_multiplier_small {r Z a b h δ : ℝ}
    (hr : 1 ≤ r) (hZ : 0 < Z) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Z / 2) (hh : h ≤ δ) (hw : b - a ≤ 2 * r * δ * Z)
    (h0 : |(r - 1) * (a / (Z - a)) - 1| ≤ 4 * r * h) :
    |(r - 1) * (a / (Z - b)) - 1| ≤ sizeConstant r * δ := by
  have z₁ : 0 < Z - a := by linarith
  have z₂ : 0 < Z - b := by linarith
  have e : (r - 1) * (a / (Z - b)) - 1 =
      ((r - 1) * (a / (Z - a)) - 1) + (r - 1) * (a / (Z - a)) * ((b - a) / (Z - b)) := by
    field_simp
    ring
  have d0 : 0 ≤ δ := by
    by_contra! hn
    have x := mul_neg_of_pos_of_neg (show 0 < 2 * r by positivity) hn
    have y := mul_neg_of_neg_of_pos x hZ
    linarith
  have t₁ : a / (Z - a) ≤ 1 := (div_le_iff₀ z₁).2 (by linarith)
  have t₂ : (b - a) / (Z - b) ≤ 4 * r * δ := by
    apply (div_le_iff₀ z₂).2
    have h := mul_le_mul_of_nonneg_left (show Z / 2 ≤ Z - b by linarith) (show 0 ≤ 4 * r * δ by positivity)
    linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (r - 1) * (a / (Z - a)) * ((b - a) / (Z - b)))]
  have m := mul_le_mul (mul_le_mul_of_nonneg_left t₁ (sub_nonneg.2 hr)) t₂
    (div_nonneg (sub_nonneg.2 hab) z₂.le) (by linarith : 0 ≤ (r - 1) * 1)
  have h := h0.trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4 * r))
  dsimp [sizeConstant]
  nlinarith [mul_nonneg (show 0 ≤ r by linarith) (mul_nonneg (sub_nonneg.2 hr) d0)]

theorem small_parameters {r ε C : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) (hC : 0 < C) :
    ∃ δ θ ρ t e : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < θ ∧ 0 < ρ ∧ 0 < t ∧ 0 < e ∧
      28 * δ + 14 * (t + (1 / (4 * t)) * (errorConstant r * δ)) +
        14 * (ρ + 2) * θ + 2 / ρ^2 * 4 + (32 / θ^2) * ((C^2 + 2*C) * δ) ≤ e ∧
      432 * r * e + 192 * δ^2 ≤ ε / 2 := by
  let e := ε / (2000 * r)
  let t := e / 112
  let ρ := 1 + 64 / e
  let θ := e / (112 * (ρ + 2))
  let c := 1 + 28 + 14 * (1 / (4 * t)) * errorConstant r + (32 / θ^2) * (C^2 + 2*C)
  have ep : 0 < e := by dsimp [e]; positivity
  have tp : 0 < t := by dsimp [t]; positivity
  have pp : 0 < ρ := by dsimp [ρ]; positivity
  have θp : 0 < θ := by dsimp [θ]; positivity
  have cp : 0 < c := by dsimp [c, errorConstant, sizeConstant]; positivity
  let δ := min (1 / 8) (min (ε / 768) (e / (4 * c)))
  have dp : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have d8 : δ ≤ 1 / 8 := min_le_left _ _
  have dε : δ ≤ ε / 768 := (min_le_right _ _).trans (min_le_left _ _)
  have de : δ ≤ e / (4 * c) := (min_le_right _ _).trans (min_le_right _ _)
  have mc : c * δ ≤ e / 4 := by
    have q := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * c)).1 de
    nlinarith
  have rt : 14 * t = e / 8 := by dsimp [t]; ring
  have rθ : 14 * (ρ + 2) * θ = e / 8 := by dsimp [θ]; field_simp; ring
  have rp : 2 / ρ^2 * 4 ≤ e / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have eρ : e * ρ = e + 64 := by dsimp [ρ]; field_simp
    have rho1 : 1 ≤ ρ := by dsimp [ρ]; exact le_add_of_nonneg_right (by positivity)
    have q := mul_le_mul_of_nonneg_left rho1 (show 0 ≤ e * ρ by positivity)
    nlinarith
  refine ⟨δ, θ, ρ, t, e, dp, d8, θp, pp, tp, ep, ?_, ?_⟩
  · rw [rθ]
    have z : 28 * δ + 14 * ((1 / (4 * t)) * (errorConstant r * δ)) +
        (32 / θ^2) * ((C^2 + 2*C) * δ) = c * δ - δ := by dsimp [c]; ring
    linarith
  · have es : 432 * r * e = (432 / 2000) * ε := by dsimp [e]; field_simp <;> ring
    have ds : δ^2 ≤ δ := by nlinarith [mul_nonneg dp.le (show 0 ≤ 1 - δ by linarith)]
    linarith

end Exchange
