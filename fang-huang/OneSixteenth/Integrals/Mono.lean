module
public import Mathlib

@[expose] public section

/-! Step 3, monotonicity core. After the substitutions of `Thin.lean`,
`B(r)/√r` is a constant times `H r = ∫_0^{√r} h r y dy` with
`h r y = √(1 - y²/r) (1 - p y²/r)^(r-1)`, and `h r y` is pointwise nondecreasing in
`r ≥ 1`. -/

open Real Set Filter Topology

namespace FangHuang.SG.Int

noncomputable def hh (s y : ℝ) : ℝ := √(1 - y ^ 2 / s) * (1 - 3/25 * y ^ 2 / s) ^ (s - 1)

noncomputable def phi (a s : ℝ) : ℝ := (1/2) * Real.log (1 - a / s) + (s - 1) * Real.log (1 - 3/25 * a / s)

noncomputable def phi' (a s : ℝ) : ℝ := (1/2) * ((a / s ^ 2) / (1 - a / s)) +
  (Real.log (1 - 3/25 * a / s) + (s - 1) * ((3/25 * a / s ^ 2) / (1 - 3/25 * a / s)))

lemma hasDerivAt_log_one_sub {c s : ℝ} (hs : s ≠ 0) (hc : 1 - c / s ≠ 0) :
    HasDerivAt (fun s => Real.log (1 - c / s)) ((c / s ^ 2) / (1 - c / s)) s := by
  have h1 : HasDerivAt (fun s => 1 - c / s) (c / s ^ 2) s := by
    have := ((hasDerivAt_inv hs).const_mul c).const_sub 1
    convert this using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp
  exact h1.log hc

lemma phi_deriv {a s : ℝ} (ha : 0 ≤ a) (has : a < s) : HasDerivAt (phi a) (phi' a s) s := by
  have hs : 0 < s := lt_of_le_of_lt ha has
  have h1 : 0 < 1 - a / s := by rw [sub_pos, div_lt_one hs]; exact has
  have h2 : 0 < 1 - 3/25 * a / s := by
    rw [sub_pos, div_lt_one hs]; linarith
  have d1 := hasDerivAt_log_one_sub (c := a) hs.ne' h1.ne'
  have d2 := hasDerivAt_log_one_sub (c := 3/25 * a) hs.ne' h2.ne'
  have d3 := ((hasDerivAt_id s).sub_const 1).mul d2
  have := (d1.const_mul (1/2)).add d3
  convert this using 1
  · rfl
  · simp only [phi', id]; ring

lemma phi'_nonneg {a s : ℝ} (ha : 0 ≤ a) (has : a < s) : 0 ≤ phi' a s := by
  have hs : 0 < s := lt_of_le_of_lt ha has
  set z := a / s with hz
  have hz0 : 0 ≤ z := div_nonneg ha hs.le
  have hz1 : z < 1 := by rw [hz, div_lt_one hs]; exact has
  have e1 : a / s ^ 2 = z / s := by rw [hz]; field_simp
  have e2 : 3/25 * a / s = 3/25 * z := by rw [hz]; ring
  have e3 : 3/25 * a / s ^ 2 = 3/25 * z / s := by rw [hz]; field_simp
  simp only [phi']
  rw [e1, e2, e3]
  have hq : 0 < 1 - 3/25 * z := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hq
  have hl : -(3/25 * z) / (1 - 3/25 * z) ≤ Real.log (1 - 3/25 * z) := by
    have hq' := hq.ne'
    convert hlog using 1; rw [inv_eq_one_div, one_sub_div hq']; congr 1; ring
  have key : 3/25 * z / (1 - 3/25 * z) ≤ (1/2) * (z / (1 - z)) := by
    rw [div_le_iff₀ hq]
    rw [show (1/2) * (z / (1 - z)) * (1 - 3/25 * z) = z * (1 - 3/25 * z) / (2 * (1 - z)) by
      field_simp]
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have : 0 ≤ (1/2) * (z / s / (1 - z)) - (3/25 * z / s / (1 - 3/25 * z)) := by
    rw [show (1/2) * (z / s / (1 - z)) - (3/25 * z / s / (1 - 3/25 * z)) =
      ((1/2) * (z / (1 - z)) - 3/25 * z / (1 - 3/25 * z)) / s by field_simp]
    apply div_nonneg _ hs.le; linarith
  have e4 : (s - 1) * (3/25 * z / s / (1 - 3/25 * z)) =
      3/25 * z / (1 - 3/25 * z) - 3/25 * z / s / (1 - 3/25 * z) := by
    field_simp
  rw [e4]
  have e5 : -(3/25 * z) / (1 - 3/25 * z) = -(3/25 * z / (1 - 3/25 * z)) := by ring
  rw [e5] at hl
  linarith

lemma phi_mono {a m : ℝ} (ha : 0 ≤ a) (ham : a < m) : MonotoneOn (phi a) (Ici m) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici m) (f' := phi' a)
  · intro s hs
    exact (phi_deriv ha (lt_of_lt_of_le ham hs)).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    exact (phi_deriv ha (lt_trans ham hs)).hasDerivWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    exact phi'_nonneg ha (lt_trans ham hs)

lemma hh_eq_exp {y s : ℝ} (hys : y ^ 2 < s) : hh s y = Real.exp (phi (y ^ 2) s) := by
  have hs : 0 < s := lt_of_le_of_lt (sq_nonneg y) hys
  have h1 : 0 < 1 - y ^ 2 / s := by rw [sub_pos, div_lt_one hs]; exact hys
  have h2 : 0 < 1 - 3/25 * y ^ 2 / s := by
    rw [sub_pos, div_lt_one hs]; nlinarith [sq_nonneg y]
  rw [hh, phi, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2,
    ← Real.exp_add]
  congr 1; ring

lemma hh_nonneg (s y : ℝ) (hs : 0 < s) (hy : y ^ 2 ≤ s) : 0 ≤ hh s y := by
  have h2 : 0 ≤ 1 - 3/25 * y ^ 2 / s := by
    rw [sub_nonneg, div_le_one hs]; nlinarith [sq_nonneg y]
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h2 _)

theorem hh_mono {y m r : ℝ} (hm : 1 ≤ m) (hmr : m ≤ r) (hym : y ^ 2 ≤ m) :
    hh m y ≤ hh r y := by
  rcases eq_or_lt_of_le hym with h | h
  · have : hh m y = 0 := by
      rw [hh, h, div_self (by linarith), sub_self, Real.sqrt_zero, zero_mul]
    rw [this]; exact hh_nonneg r y (by linarith) (by linarith)
  · rw [hh_eq_exp h, hh_eq_exp (lt_of_lt_of_le h hmr)]
    exact Real.exp_le_exp.mpr (phi_mono (sq_nonneg y) h (Set.mem_Ici.mpr le_rfl) hmr hmr)

end FangHuang.SG.Int
