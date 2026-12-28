module

public import FixedProof.Locate.Loc1
public import FixedProof.Locate.Loc2
public import FixedProof.Locate.Block2

@[expose] public section

/-!
# Theorem 56: the numbers of the regime `8r+8 ≤ t`, `t^64 ≤ w`, with `θ = 1/√w`, `z = tθ`
-/

open Finset LastTools

namespace Locate

theorem regime_pack {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (t8 : 8 * (r : ℝ) + 8 ≤ x.t) (h64 : (x.t : ℝ) ^ 64 ≤ x.w) :
    0 < x.n ∧ 0 < x.d ∧ x.d < x.n ∧ (0 : ℝ) < x.n ∧ 0 < x.w ∧ 1 ≤ x.w ∧ 8 * (x.t : ℝ) ≤ x.w ∧ 4 * (r : ℝ) ≤ x.w ∧
    (x.t : ℝ) ^ 3 ≤ x.w ∧ (1 / √x.w) ^ 2 = 1 / x.w ∧
    0 < 1 / √x.w ∧ 1 / √x.w ≤ x.t * (1 / √x.w) ∧ x.t * (1 / √x.w) ≤ 1 ∧
    (x.t : ℝ) ^ 32 * (1 / √x.w) ≤ 1 ∧ (x.t * (1 / √x.w)) ^ 2 ≤ 1 / √x.w ∧ pw (x.t * (1 / √x.w)) ≤ 1 / √x.w ∧
    (1 + Real.log x.w) ^ 2 * (x.t * (1 / √x.w)) ^ 2 ≤ 1 / √x.w ∧ x.t * (1 / √x.w) ≤ 1 / x.t ∧
    Reg r x.n x.d x.t x.u (1 / r) (dq x) (1 / √x.w) ∧ dq x ≤ x.t * (1 / √x.w) ∧ 1 ≤ (x.n : ℝ) * (1 / √x.w) ^ 2 ∧
    (2 * (x.t : ℝ) + x.u) / x.n = x.t * (1 / √x.w) ^ 2 ∧ (x.t : ℝ) * (1 / √x.w) ^ 2 ≤ (x.t * (1 / √x.w)) ^ 2 ∧
    1 / (r : ℝ) ≤ (x.d : ℝ) / x.n ∧ (x.d : ℝ) / x.n ≤ 3 / 8 ∧ 2 * (x.t : ℝ) + x.u ≤ x.n / 8 := by
  obtain ⟨hn, ht1, hu, hw0, ew⟩ := data_reals x
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have t2 : (2 : ℝ) ≤ x.t := by linarith
  obtain ⟨R32, Rz2, Rpz, Rlog, Rz, w1⟩ := regime_nums t2 h64
  have s0 : 0 < √x.w := Real.sqrt_pos.2 hw0
  have θ0 : 0 < 1 / √x.w := by positivity
  have θz : 1 / √x.w ≤ x.t * (1 / √x.w) := le_mul_of_one_le_left θ0.le (by linarith)
  have z1 : x.t * (1 / √x.w) ≤ 1 := Rz.trans (by rw [div_le_one (by linarith)]; linarith)
  have tp : (0 : ℝ) < x.t := by linarith
  have t4 : (x.t : ℝ) ^ 4 ≤ x.w := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h64
  have t8t : 8 * (x.t : ℝ) ^ 3 ≤ (x.t : ℝ) ^ 4 := by
    have : (x.t : ℝ) ^ 3 * 8 ≤ (x.t : ℝ) ^ 3 * x.t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc 8 * (x.t : ℝ) ^ 3 = (x.t : ℝ) ^ 3 * 8 := by ring
      _ ≤ (x.t : ℝ) ^ 3 * x.t := this
      _ = x.t ^ 4 := by ring
  have tt3 : (x.t : ℝ) ≤ x.t ^ 3 := by
    calc (x.t : ℝ) = x.t ^ 1 := (pow_one _).symm
      _ ≤ x.t ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hw8 : 8 * (x.t : ℝ) ≤ x.w := by linarith
  have hwr : 4 * (r : ℝ) ≤ x.w := by linarith
  have h3 : ((x.t : ℝ) + r) ^ 3 ≤ x.w := by
    have a : ((x.t : ℝ) + r) ^ 3 ≤ (2 * x.t) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have e : (2 * (x.t : ℝ)) ^ 3 = 8 * x.t ^ 3 := by ring
    linarith
  have hw3 : (x.t : ℝ) ^ 3 ≤ x.w := by
    have : (x.t : ℝ) ^ 3 ≤ ((x.t : ℝ) + r) ^ 3 := pow_le_pow_left₀ tp.le (by linarith) 3
    linarith
  have hθ2 : (1 / √x.w) ^ 2 = 1 / x.w := by rw [div_pow, one_pow, Real.sq_sqrt hw0.le]
  have pl := LastClose.data_p_le_three_eighths hr x hw8
  have pg := LastClose.data_p_ge x
  have hd0 : 0 < x.d := by
    have : (0 : ℝ) < x.d / x.n := lt_of_lt_of_le (by positivity) pg
    exact_mod_cast (div_pos_iff_of_pos_right hn).1 this
  have hdn : x.d < x.n := by
    have : (x.d : ℝ) / x.n < 1 := lt_of_le_of_lt pl (by norm_num)
    exact_mod_cast (div_lt_one hn).1 this
  have θh : 1 / √x.w ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ √x.w := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
  have hq : dq x ≤ x.t * (1 / √x.w) := by
    have h1 := dq_le x
    have : ((x.t : ℝ) + r) / x.w ≤ 2 * x.t / x.w := div_le_div_of_nonneg_right (by linarith) hw0.le
    have e : 2 * (x.t : ℝ) / x.w = x.t * (1 / √x.w) * (2 * (1 / √x.w)) := by
      rw [show (x.t : ℝ) * (1 / √x.w) * (2 * (1 / √x.w)) = 2 * x.t * (1 / √x.w) ^ 2 by ring, hθ2]; ring
    have : x.t * (1 / √x.w) * (2 * (1 / √x.w)) ≤ x.t * (1 / √x.w) :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    linarith
  have hwn := LastClose.data_w_le_half_n x
  have nθ : 1 ≤ (x.n : ℝ) * (1 / √x.w) ^ 2 := by
    rw [hθ2, mul_one_div, le_div_iff₀ hw0]; linarith
  have tw : (2 * (x.t : ℝ) + x.u) / x.n = x.t * (1 / √x.w) ^ 2 := by
    rw [hθ2, div_eq_iff hn.ne']; field_simp; linarith
  have tθz : (x.t : ℝ) * (1 / √x.w) ^ 2 ≤ (x.t * (1 / √x.w)) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ ht1 (by norm_num)) (by positivity)
  have a1 : 2 * (x.t : ℝ) + x.u ≤ x.n / 8 := by
    have : (x.w : ℝ) * (2 * x.t + x.u) ≤ x.w * (x.n / 8) := by
      rw [ew]; have := mul_le_mul_of_nonneg_left (show (x.t : ℝ) ≤ x.w / 8 by linarith) hn.le
      linarith
    exact le_of_mul_le_mul_left this hw0
  exact ⟨LastClose.data_n_pos x, hd0, hdn, hn, hw0, w1, hw8, hwr, hw3, hθ2, θ0, θz, z1, R32, Rz2, Rpz, Rlog, Rz,
    data_reg hr x hw8 hwr h3, hq, nθ, tw, tθz, pg, pl, a1⟩

end Locate
