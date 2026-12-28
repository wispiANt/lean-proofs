module

public import FixedProof.Close.Numbers
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Finset Real
open scoped RealInnerProductSpace

namespace LastClose

/-! ## Exact formula for `λ_j` and Lemma 14 -/

lemma zCut_eq_lam_mul_z {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r)
    (hw : 8 * (x.t : ℝ) ≤ x.w) (j : ℕ) :
    zCut x j = lam x j * x.z := by
  unfold lam; rw [div_mul_cancel₀ _ (data_z_pos hr x hw).ne']

/-- (6.1): `λ_j = (√y + 1/√y) / 2` where `y = j (n - w) / (w (n - j))`. -/
lemma lam_eq_half_sum {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w)
    {j : ℕ} (hj0 : 0 < j) (hjn : j < x.n) :
    let y : ℝ := (j : ℝ) * (x.n - x.w) / (x.w * (x.n - j))
    lam x j = (√y + (√y)⁻¹) / 2 := by
  intro y
  have hn : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
  have hnj : (0 : ℝ) < (x.n : ℝ) - j := by
    have hlt : (j : ℝ) < x.n := by exact_mod_cast hjn
    linarith
  have hw0 := data_w_pos x
  have hnw := data_sub_w_pos x
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
  have hu : (0 : ℝ) ≤ x.u := Nat.cast_nonneg _
  have hsig := sig_pos hr x hw
  have hy_pos : 0 < y := by positivity
  have hnorm_eq : ‖prefVec x.n j‖ = √((j : ℝ) * (x.n - j) / x.n) := by
    have hsq := norm_sq_prefVec hjn.le
    have : (j : ℝ) * (1 - (j : ℝ) / x.n) = (j : ℝ) * (x.n - j) / x.n := by field_simp
    rw [this] at hsq
    rw [← sqrt_sq (norm_nonneg _), hsq]
  have hw_eq : x.w * (2 * (x.t : ℝ) + x.u) = x.n * x.t := by
    unfold Last.Data.w; field_simp
  have hnw_eq : ((x.n : ℝ) - x.w) * (2 * (x.t : ℝ) + x.u) = x.n * (x.t + x.u) := by linarith
  have hnum : (x.t : ℝ) + x.u * j / x.n =
      (2 * (x.t : ℝ) + x.u) / (x.n : ℝ) ^ 2 * (x.w * (x.n - j) + (x.n - x.w) * j) := by
    have h2 : 2 * (x.t : ℝ) + x.u ≠ 0 := by linarith
    have hn0 : (x.n : ℝ) ≠ 0 := hn.ne'
    have hkey : (2 * (x.t : ℝ) + x.u) * (x.w * (x.n - j) + (x.n - x.w) * j) =
        x.n ^ 2 * (x.t + x.u * j / x.n) := by
      have : x.w * (x.n - j) + (x.n - x.w) * j = x.w * (x.n - 2 * j) + x.n * j := by ring
      calc (2 * (x.t : ℝ) + x.u) * (x.w * (x.n - j) + (x.n - x.w) * j)
          = (x.w * (2 * (x.t : ℝ) + x.u)) * (x.n - 2 * j) + (2 * (x.t : ℝ) + x.u) * x.n * j := by
              rw [this]; ring
        _ = (x.n * x.t) * (x.n - 2 * j) + (2 * (x.t : ℝ) + x.u) * x.n * j := by rw [hw_eq]
        _ = x.n ^ 2 * x.t + x.n * x.u * j := by ring
        _ = x.n ^ 2 * (x.t + x.u * j / x.n) := by field_simp
    calc (x.t : ℝ) + x.u * j / x.n
        = x.n ^ 2 * (x.t + x.u * j / x.n) / x.n ^ 2 := by field_simp
      _ = (2 * (x.t : ℝ) + x.u) * (x.w * (x.n - j) + (x.n - x.w) * j) / x.n ^ 2 := by rw [hkey]
      _ = _ := by ring
  have hprod : √((x.t : ℝ) * (x.t + x.u)) * √((j : ℝ) * (x.n - j)) =
      (2 * (x.t : ℝ) + x.u) / x.n * √(x.w * (x.n - x.w) * j * (x.n - j)) := by
    have hmul_eq : (x.t : ℝ) * (x.t + x.u) * ((j : ℝ) * (x.n - j)) =
        ((2 * (x.t : ℝ) + x.u) / x.n) ^ 2 * (x.w * (x.n - x.w) * j * (x.n - j)) := by
      have htu : (x.n : ℝ) ^ 2 * ((x.t : ℝ) * (x.t + x.u)) =
          (2 * (x.t : ℝ) + x.u) ^ 2 * (x.w * (x.n - x.w)) := by
        calc (x.n : ℝ) ^ 2 * ((x.t : ℝ) * (x.t + x.u))
            = (x.n * x.t) * (x.n * (x.t + x.u)) := by ring
          _ = (x.w * (2 * (x.t : ℝ) + x.u)) * (((x.n : ℝ) - x.w) * (2 * (x.t : ℝ) + x.u)) := by
              rw [hw_eq, hnw_eq]
          _ = _ := by ring
      have hn0 : (x.n : ℝ) ≠ 0 := hn.ne'
      have hdiv : ((2 * (x.t : ℝ) + x.u) / x.n) ^ 2 * (x.w * (x.n - x.w) * j * (x.n - j)) =
          ((2 * (x.t : ℝ) + x.u) ^ 2 * (x.w * (x.n - x.w))) * ((j : ℝ) * (x.n - j)) / x.n ^ 2 := by
        ring
      rw [hdiv, ← htu]; field_simp
    rw [← sqrt_mul (by positivity), hmul_eq, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  have hden : r * sig x * ‖prefVec x.n j‖ * x.z =
      2 * (2 * (x.t : ℝ) + x.u) / (x.n : ℝ) ^ 2 * √(x.w * (x.n - x.w) * j * (x.n - j)) := by
    rw [data_z_eq_sig, hnorm_eq, sqrt_div (by positivity)]
    have hsn : √(x.n : ℝ) ≠ 0 := (sqrt_pos.mpr hn).ne'
    have hs : √((x.n : ℝ)) ^ 2 = x.n := sq_sqrt hn.le
    calc r * sig x * (√((j : ℝ) * (x.n - j)) / √(x.n : ℝ)) *
          (2 * √((x.t : ℝ) * (x.t + x.u)) / (r * sig x * √(x.n : ℝ)))
        = 2 * (√((x.t : ℝ) * (x.t + x.u)) * √((j : ℝ) * (x.n - j))) / (√(x.n : ℝ) ^ 2) := by
          field_simp
      _ = 2 * (√((x.t : ℝ) * (x.t + x.u)) * √((j : ℝ) * (x.n - j))) / x.n := by rw [hs]
      _ = _ := by rw [hprod]; ring
  unfold lam zCut
  rw [div_div, hnum, hden]
  have h2tu : 2 * (x.t : ℝ) + x.u ≠ 0 := by linarith
  have hsq_pos : 0 < √(x.w * (x.n - x.w) * j * (x.n - j)) := by positivity
  have hsimp : ((2 * (x.t : ℝ) + x.u) / (x.n : ℝ) ^ 2 * (x.w * (x.n - j) + (x.n - x.w) * j)) /
      (2 * (2 * (x.t : ℝ) + x.u) / (x.n : ℝ) ^ 2 * √(x.w * (x.n - x.w) * j * (x.n - j))) =
      (x.w * (x.n - j) + (x.n - x.w) * j) / (2 * √(x.w * (x.n - x.w) * j * (x.n - j))) := by
    field_simp
  rw [hsimp]
  have hsyp : √y ≠ 0 := (sqrt_pos.mpr hy_pos).ne'
  have hsy2 : √y ^ 2 = y := sq_sqrt hy_pos.le
  have hsq_eq : √y = √((j : ℝ) * (x.n - x.w)) / √(x.w * (x.n - j)) := sqrt_div (by positivity) _
  have h1 : √((j : ℝ) * (x.n - x.w)) * √(x.w * (x.n - j)) =
      √(x.w * (x.n - x.w) * j * (x.n - j)) := by
    rw [← sqrt_mul (by positivity)]; congr 1; ring
  have h2 : √((j : ℝ) * (x.n - x.w)) ≠ 0 := by positivity
  have h3 : √(x.w * (x.n - j)) ≠ 0 := by positivity
  have h4 : √((j : ℝ) * (x.n - x.w)) ^ 2 = (j : ℝ) * (x.n - x.w) := sq_sqrt (by positivity)
  have h5 : √(x.w * (x.n - j)) ^ 2 = x.w * (x.n - j) := sq_sqrt (by positivity)
  symm
  calc (√y + (√y)⁻¹) / 2
      = (√y ^ 2 + 1) / (2 * √y) := by field_simp
    _ = (√((j : ℝ) * (x.n - x.w)) ^ 2 + √(x.w * (x.n - j)) ^ 2) /
        (2 * (√((j : ℝ) * (x.n - x.w)) * √(x.w * (x.n - j)))) := by
          rw [hsy2, hsq_eq]; dsimp only [y]; rw [h4, h5]; field_simp; exact h5
    _ = (x.w * (x.n - j) + (x.n - x.w) * j) / (2 * √(x.w * (x.n - x.w) * j * (x.n - j))) := by
          rw [h4, h5, h1]; ring

lemma lam_ge_one {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w)
    {j : ℕ} (hj0 : 0 < j) (hjn : j < x.n) : 1 ≤ lam x j := by
  rw [lam_eq_half_sum hr x hw hj0 hjn]
  have hw0 := data_w_pos x
  have hnw := data_sub_w_pos x
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
  have hnj : (0 : ℝ) < (x.n : ℝ) - j := by
    have hlt : (j : ℝ) < x.n := by exact_mod_cast hjn
    linarith
  set s := √((j : ℝ) * (x.n - x.w) / (x.w * (x.n - j)))
  have hs : 0 < s := by positivity
  have hsq : 0 ≤ (s - 1) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hmul : 2 * s ≤ s ^ 2 + 1 := by linarith
  have := div_le_div_of_nonneg_right hmul hs.le
  rw [show (s ^ 2 + 1) / s = s + s⁻¹ by field_simp,
      show 2 * s / s = 2 by field_simp] at this
  linarith

lemma half_sum_sub_one_eq_cosh {y : ℝ} (hy : 0 < y) :
    (√y + (√y)⁻¹) / 2 - 1 = Real.cosh (|Real.log y| / 2) - 1 := by
  have he : rexp (Real.log y / 2) = √y := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hy]; ring_nf
  have hcosh : Real.cosh (|Real.log y| / 2) = Real.cosh (Real.log y / 2) := by
    rcases le_total 0 (Real.log y) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_div, Real.cosh_neg]
  rw [hcosh, Real.cosh_eq, he, exp_neg, he]

private lemma self_le_sinh' {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hderiv : ∀ v : ℝ, HasDerivAt (fun v => Real.sinh v - v) (Real.cosh v - 1) v := by
    intro v
    have hs : (fun v => Real.sinh v - v) = fun v => (rexp v - rexp (-v)) / 2 - v := by
      ext w; rw [Real.sinh_eq]
    rw [hs]
    have hd1 : HasDerivAt (fun v => (rexp v - rexp (-v)) / 2) ((rexp v + rexp (-v)) / 2) v := by
      have ha := Real.hasDerivAt_exp v
      have hb := (Real.hasDerivAt_exp (-v)).scomp v (hasDerivAt_neg v)
      exact ((ha.sub hb).div_const 2).congr_deriv (by ring)
    exact (hd1.sub (hasDerivAt_id v)).congr_deriv (by rw [Real.cosh_eq])
  have hmono : MonotoneOn (fun v => Real.sinh v - v) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun v _ => (hderiv v).continuousAt.continuousWithinAt)
      (fun v _ => (hderiv v).differentiableAt.differentiableWithinAt) fun v _ => ?_
    rw [(hderiv v).deriv, Real.cosh_eq]
    have h1 : 0 ≤ (rexp (v / 2) - rexp (-(v / 2))) ^ 2 := sq_nonneg _
    have ha1 : rexp (v / 2) * rexp (v / 2) = rexp v := by rw [← exp_add]; ring_nf
    have ha2 : rexp (-(v / 2)) * rexp (-(v / 2)) = rexp (-v) := by rw [← exp_add]; ring_nf
    have ha3 : rexp (v / 2) * rexp (-(v / 2)) = 1 := by rw [← exp_add]; simp
    nlinarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simpa [Real.sinh_zero] using this

lemma cosh_sub_one_ge_half_sq (a : ℝ) : a ^ 2 / 2 ≤ Real.cosh a - 1 := by
  have h1 : 2 * Real.sinh (a / 2) ^ 2 = Real.cosh a - 1 := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have ha1 : rexp (a / 2) * rexp (a / 2) = rexp a := by rw [← exp_add]; ring_nf
    have ha2 : rexp (-(a / 2)) * rexp (-(a / 2)) = rexp (-a) := by rw [← exp_add]; ring_nf
    have ha3 : rexp (a / 2) * rexp (-(a / 2)) = 1 := by rw [← exp_add]; simp
    nlinarith
  have h2 : |a / 2| ≤ |Real.sinh (a / 2)| := by
    rcases le_total 0 (a / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (h.trans (self_le_sinh' h))]
      exact self_le_sinh' h
    · have hs := self_le_sinh' (show 0 ≤ -(a / 2) by linarith)
      rw [Real.sinh_neg] at hs
      rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
      linarith
  have h3 : (a / 2) ^ 2 ≤ Real.sinh (a / 2) ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h2
    rwa [← sq, ← sq, sq_abs, sq_abs] at this
  linarith

lemma cosh_sub_one_le_sq {a : ℝ} (ha : |a| ≤ 1) : Real.cosh a - 1 ≤ a ^ 2 := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_bound (x := a) ha (n := 2) (by norm_num)
  have h2 := Real.exp_bound (x := -a) (by simpa using ha) (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h1 h2
  have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have h1' : rexp a - (1 + a) ≤ a ^ 2 * (3 / 4) := by linarith [(abs_le.mp h1).2]
  have h2' : rexp (-a) - (1 - a) ≤ a ^ 2 * (3 / 4) := by linarith [(abs_le.mp h2).2]
  have hsq : 0 ≤ a ^ 2 := sq_nonneg a
  linarith

/-- Log ratio bound for `y_m / y = (w / m) * ((n - m) / (n - w))`. -/
lemma abs_log_ym_div_y_le {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) {m : ℕ}
    (hwr : 4 * (r : ℝ) ≤ x.w) (hm : |(m : ℝ) - x.w| ≤ r) :
    let ratio : ℝ := (x.w / m) * ((x.n - m) / (x.n - x.w))
    0 < ratio ∧ |Real.log ratio| ≤ 4 * (r : ℝ) / x.w := by
  intro ratio
  have hw0 := data_w_pos x
  have hwh := data_w_le_half_n x
  have hnw : x.w ≤ (x.n : ℝ) - x.w := by linarith
  have hmw : |x.w - m| ≤ r := by rwa [abs_sub_comm]
  have hm_lo : x.w / 2 ≤ m := by linarith [(abs_le.mp hm).1]
  have hnm_lo : ((x.n : ℝ) - x.w) / 2 ≤ (x.n : ℝ) - m := by linarith [(abs_le.mp hm).2]
  have hm_pos : (0 : ℝ) < m := by linarith
  have hnw_pos : (0 : ℝ) < (x.n : ℝ) - x.w := by linarith
  have hnm_pos : (0 : ℝ) < (x.n : ℝ) - m := by linarith
  have hrat_pos : 0 < ratio := by positivity
  have hrr : (r : ℝ) / x.w ≤ 1 / 4 := by rw [div_le_div_iff₀ hw0 (by norm_num)]; linarith
  have hprod_bd : (1 + 2 * (r : ℝ) / x.w) * (1 + (r : ℝ) / x.w) ≤ 1 + 4 * (r : ℝ) / x.w := by
    rw [show 2 * (r : ℝ) / x.w = 2 * ((r : ℝ) / x.w) by ring,
        show 4 * (r : ℝ) / x.w = 4 * ((r : ℝ) / x.w) by ring]
    have hu0 : 0 ≤ (r : ℝ) / x.w := by positivity
    nlinarith
  have hle1 : ratio ≤ 1 + 4 * (r : ℝ) / x.w := by
    have ha : x.w / m ≤ 1 + 2 * (r : ℝ) / x.w := by
      rw [div_le_iff₀ hm_pos]
      have h1 : (r : ℝ) ≤ 2 * (r : ℝ) / x.w * m := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hw0]; nlinarith
      linarith [(abs_le.mp hmw).2]
    have hb : ((x.n : ℝ) - m) / ((x.n : ℝ) - x.w) ≤ 1 + (r : ℝ) / x.w := by
      rw [div_le_iff₀ hnw_pos]
      have h1 : (r : ℝ) ≤ (r : ℝ) / x.w * ((x.n : ℝ) - x.w) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hw0]; nlinarith
      linarith [(abs_le.mp hmw).2]
    exact (mul_le_mul ha hb (by positivity) (by positivity)).trans hprod_bd
  have hle2 : ratio⁻¹ ≤ 1 + 4 * (r : ℝ) / x.w := by
    have hinv : ratio⁻¹ = ((m : ℝ) / x.w) * (((x.n : ℝ) - x.w) / ((x.n : ℝ) - m)) := by
      unfold ratio; field_simp
    rw [hinv]
    have ha : (m : ℝ) / x.w ≤ 1 + (r : ℝ) / x.w := by
      rw [div_le_iff₀ hw0]; have := (abs_le.mp hm).2; field_simp; linarith
    have hb : ((x.n : ℝ) - x.w) / ((x.n : ℝ) - m) ≤ 1 + 2 * (r : ℝ) / x.w := by
      rw [div_le_iff₀ hnm_pos]
      have h1 : (r : ℝ) ≤ 2 * (r : ℝ) / x.w * ((x.n : ℝ) - m) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hw0]; nlinarith
      linarith [(abs_le.mp hm).2]
    exact (mul_le_mul ha hb (by positivity) (by positivity)).trans (by rwa [mul_comm])
  refine ⟨hrat_pos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hrat_pos)
    rw [Real.log_inv] at h; linarith
  · have h := Real.log_le_sub_one_of_pos hrat_pos
    linarith

private lemma m_pos_lt_n {r : ℕ} (x : Last.Data r) {m : ℕ}
    (hwr : 4 * (r : ℝ) ≤ x.w) (hm : |(m : ℝ) - x.w| ≤ r) : 0 < m ∧ m < x.n := by
  have hw0 := data_w_pos x
  have hwh := data_w_le_half_n x
  have h1 : (0 : ℝ) < m := by linarith [(abs_le.mp hm).1]
  have h2 : (m : ℝ) < x.n := by linarith [(abs_le.mp hm).2]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **Lemma 14 (second part):** `λ_m - 1 ≤ 4 r² / w²`. -/
theorem lam_m_sub_one_le {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) {m : ℕ}
    (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w) (hm : |(m : ℝ) - x.w| ≤ r) :
    lam x m - 1 ≤ 4 * (r : ℝ) ^ 2 / x.w ^ 2 := by
  obtain ⟨hm0, hmn⟩ := m_pos_lt_n x hwr hm
  have hw0 := data_w_pos x
  have hnw := data_sub_w_pos x
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hnm : (0 : ℝ) < (x.n : ℝ) - m := by
    have hlt : (m : ℝ) < x.n := by exact_mod_cast hmn
    linarith
  set y : ℝ := (m : ℝ) * (x.n - x.w) / (x.w * (x.n - m))
  have hy_pos : 0 < y := by positivity
  have hinv_eq : y⁻¹ = (x.w / m) * (((x.n : ℝ) - m) / ((x.n : ℝ) - x.w)) := by
    dsimp only [y]; field_simp
  have ⟨_, hlog⟩ := abs_log_ym_div_y_le hr x hwr hm
  rw [← hinv_eq, Real.log_inv, abs_neg] at hlog
  rw [lam_eq_half_sum hr x hw hm0 hmn, half_sum_sub_one_eq_cosh hy_pos]
  have hhalf_log : |Real.log y| / 2 ≤ 2 * (r : ℝ) / x.w := by
    rw [show 2 * (r : ℝ) / x.w = (4 * (r : ℝ) / x.w) / 2 by ring]
    exact div_le_div_of_nonneg_right hlog (by norm_num)
  have ha1 : |(|Real.log y| / 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have hrr : (r : ℝ) / x.w ≤ 1 / 4 := by rw [div_le_div_iff₀ hw0 (by norm_num)]; linarith
    have : 2 * (r : ℝ) / x.w = 2 * ((r : ℝ) / x.w) := by ring
    linarith
  calc Real.cosh (|Real.log y| / 2) - 1
      ≤ (|Real.log y| / 2) ^ 2 := cosh_sub_one_le_sq ha1
    _ ≤ (2 * (r : ℝ) / x.w) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (by positivity) hhalf_log
    _ = 4 * (r : ℝ) ^ 2 / x.w ^ 2 := by ring

/-- **Lemma 14 (first part):** `‖U_j - ⟪U_j, U_m⟫ U_m‖ ≤ 2 √r ((λ_j - 1)^{1/4} + w^{-1/2})`. -/
theorem proj_unitPref_le {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) {m j : ℕ}
    (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w) (hm : |(m : ℝ) - x.w| ≤ r)
    (hj0 : 0 < j) (hjn : j < x.n) :
    ‖unitPref x.n j - ⟪unitPref x.n j, unitPref x.n m⟫ • unitPref x.n m‖ ≤
      2 * √(r : ℝ) * ((lam x j - 1) ^ (1 / 4 : ℝ) + x.w ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨hm0, hmn⟩ := m_pos_lt_n x hwr hm
  have hw0 := data_w_pos x
  have hnw := data_sub_w_pos x
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
  have hnm : (0 : ℝ) < (x.n : ℝ) - m := by
    have hlt : (m : ℝ) < x.n := by exact_mod_cast hmn
    linarith
  have hnj : (0 : ℝ) < (x.n : ℝ) - j := by
    have hlt : (j : ℝ) < x.n := by exact_mod_cast hjn
    linarith
  have hsq_proj : ‖unitPref x.n j - ⟪unitPref x.n j, unitPref x.n m⟫ • unitPref x.n m‖ ^ 2 =
      1 - ⟪unitPref x.n j, unitPref x.n m⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_unitPref hj0 hjn, norm_smul, norm_unitPref hm0 hmn, mul_one,
      real_inner_smul_right, Real.norm_eq_abs, sq_abs]
    ring
  set ym : ℝ := (j : ℝ) * (x.n - m) / (m * (x.n - j))
  set y : ℝ := (j : ℝ) * (x.n - x.w) / (x.w * (x.n - j))
  have hym_pos : 0 < ym := by positivity
  have hy_pos : 0 < y := by positivity
  have hratio : ym / y = (x.w / m) * (((x.n : ℝ) - m) / ((x.n : ℝ) - x.w)) := by
    dsimp only [ym, y]; field_simp
  have hmin : min ym ym⁻¹ = rexp (-|Real.log ym|) := by
    rcases le_total 0 (Real.log ym) with h | h
    · rw [abs_of_nonneg h, exp_neg, exp_log hym_pos]
      exact min_eq_right (by
        have h1 : 1 ≤ ym := by rw [← exp_log hym_pos]; exact one_le_exp h
        rw [inv_le_iff_one_le_mul₀ hym_pos]; nlinarith)
    · rw [abs_of_nonpos h, neg_neg, exp_log hym_pos]
      exact min_eq_left (by
        have h1 : ym ≤ 1 := by rw [← exp_log hym_pos]; exact exp_le_one_iff.mpr h
        rw [inv_eq_one_div, le_div_iff₀ hym_pos]; nlinarith)
  have hinner : ⟪unitPref x.n j, unitPref x.n m⟫ ^ 2 = rexp (-|Real.log ym|) := by
    have := inner_unitPref_sq hj0 hjn hm0 hmn
    rw [this, show ((m : ℝ) * (x.n - j)) / ((j : ℝ) * (x.n - m)) = ym⁻¹ by
      dsimp only [ym]; field_simp]
    exact hmin
  have h1sub : 1 - rexp (-|Real.log ym|) ≤ |Real.log ym| := by
    linarith [Real.add_one_le_exp (-|Real.log ym|)]
  have ⟨_, hlog_rat⟩ := abs_log_ym_div_y_le hr x hwr hm
  rw [← hratio, Real.log_div hym_pos.ne' hy_pos.ne'] at hlog_rat
  have htri : |Real.log ym| ≤ |Real.log y| + 4 * (r : ℝ) / x.w := by
    have := abs_add_le (Real.log ym - Real.log y) (Real.log y)
    simp only [sub_add_cancel] at this; linarith
  have hlam : (|Real.log y| / 2) ^ 2 / 2 ≤ lam x j - 1 := by
    rw [lam_eq_half_sum hr x hw hj0 hjn, half_sum_sub_one_eq_cosh hy_pos]
    exact cosh_sub_one_ge_half_sq _
  have hnn : 0 ≤ lam x j - 1 := by linarith [lam_ge_one hr x hw hj0 hjn]
  have hlogy : |Real.log y| ≤ 2 * √(2 * (lam x j - 1)) := by
    have hsq : |Real.log y| ^ 2 ≤ (2 * √(2 * (lam x j - 1))) ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity)]; linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hbound_sq : ‖unitPref x.n j - ⟪unitPref x.n j, unitPref x.n m⟫ • unitPref x.n m‖ ^ 2 ≤
      4 * (r : ℝ) * ((lam x j - 1) ^ (1 / 2 : ℝ) + x.w⁻¹) := by
    rw [hsq_proj, hinner]
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have hc1 : 2 * √2 ≤ 4 * (r : ℝ) := by
      have h2 : √2 ≤ 2 := by
        calc √2 ≤ √4 := sqrt_le_sqrt (by norm_num)
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      linarith
    calc 1 - rexp (-|Real.log ym|) ≤ |Real.log ym| := h1sub
      _ ≤ |Real.log y| + 4 * r / x.w := htri
      _ ≤ 2 * √2 * √(lam x j - 1) + 4 * r * x.w⁻¹ := by
          rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hlogy
          linarith [show 4 * (r : ℝ) / x.w = 4 * r * x.w⁻¹ by ring]
      _ ≤ 4 * r * √(lam x j - 1) + 4 * r * x.w⁻¹ := by gcongr
      _ = 4 * r * ((lam x j - 1) ^ (1 / 2 : ℝ) + x.w⁻¹) := by rw [sqrt_eq_rpow]; ring
  have hroot := sqrt_le_sqrt hbound_sq
  have h4r : √(4 * (r : ℝ)) = 2 * √(r : ℝ) := by
    rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [sqrt_sq (norm_nonneg _), sqrt_mul (by positivity), h4r] at hroot
  refine hroot.trans ?_
  gcongr
  have hsum : √((lam x j - 1) ^ (1 / 2 : ℝ) + x.w⁻¹) ≤
      √((lam x j - 1) ^ (1 / 2 : ℝ)) + √(x.w⁻¹) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_sqrt (by positivity), add_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    linarith [mul_nonneg (sqrt_nonneg ((lam x j - 1) ^ (1 / 2 : ℝ))) (sqrt_nonneg x.w⁻¹)]
  refine hsum.trans_eq ?_
  rw [sqrt_eq_rpow, ← rpow_mul hnn, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      sqrt_eq_rpow, ← rpow_neg_one x.w, ← rpow_mul hw0.le, show (-1 : ℝ) * (1 / 2) = -(1 / 2) by norm_num]

end LastClose
