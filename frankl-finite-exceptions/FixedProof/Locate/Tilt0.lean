module

public import FixedProof.Locate.Best
public import FixedProof.Close.Numbers

@[expose] public section

/-! Size of the tilt coefficient `λ_T = lamT n T u` for the numbers of the problem. -/

open Finset

namespace Locate

lemma data_reals {r : ℕ} (x : Last.Data r) : (0 : ℝ) < x.n ∧ (1 : ℝ) ≤ x.t ∧ (0 : ℝ) ≤ x.u ∧ 0 < x.w ∧
    x.w * (2 * x.t + x.u) = x.n * x.t := by
  have h1 : (0 : ℝ) < x.n := by exact_mod_cast LastClose.data_n_pos x
  have h2 : (1 : ℝ) ≤ x.t := by exact_mod_cast x.ht
  refine ⟨h1, h2, Nat.cast_nonneg _, LastClose.data_w_pos x, ?_⟩
  have : 0 < 2 * (x.t : ℝ) + x.u := by have : (0 : ℝ) ≤ x.u := Nat.cast_nonneg _; linarith
  unfold Last.Data.w; field_simp

lemma lamT_sq {n : ℕ} {T u : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u) : lamT n T u ^ 2 = 4 * (T * (T + u) / n) := by
  unfold lamT; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num

lemma lamT_nonneg {n : ℕ} {T u : ℝ} : 0 ≤ lamT n T u := by unfold lamT; positivity

lemma lamT_le {r : ℕ} (x : Last.Data r) : lamT x.n x.t x.u ≤ 2 * x.t / √x.w := by
  obtain ⟨hn, ht, hu, hw, e⟩ := data_reals x
  have hs := Real.sqrt_pos.2 hw
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [lamT_sq (by linarith) hu, div_pow, Real.sq_sqrt hw.le, ← mul_div_assoc, div_le_div_iff₀ hn hw]
  have : (x.t : ℝ) * (x.w * (x.t + x.u)) ≤ x.t * (x.n * x.t) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith); nlinarith
  nlinarith

lemma lamT_ge {r : ℕ} (x : Last.Data r) : x.t / √x.w ≤ lamT x.n x.t x.u := by
  obtain ⟨hn, ht, hu, hw, e⟩ := data_reals x
  have hs := Real.sqrt_pos.2 hw
  refine abs_le_of_sq_le_sq' ?_ lamT_nonneg |>.2
  rw [lamT_sq (by linarith) hu, div_pow, Real.sq_sqrt hw.le, ← mul_div_assoc, div_le_div_iff₀ hw hn]
  have : (x.t : ℝ) * (x.n * x.t) ≤ x.t * (4 * (x.w * (x.t + x.u))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith); nlinarith [mul_nonneg hw.le hu]
  nlinarith

/-- `λ_t - λ_T ≤ 4 (t - T) / √w` -/
lemma lamT_sub {r : ℕ} (x : Last.Data r) {T : ℝ} (h0 : 0 ≤ T) (hT : T ≤ x.t) :
    0 ≤ lamT x.n x.t x.u - lamT x.n T x.u ∧ lamT x.n x.t x.u - lamT x.n T x.u ≤ 4 * (x.t - T) / √x.w := by
  obtain ⟨hn, ht, hu, hw, e⟩ := data_reals x
  have hs := Real.sqrt_pos.2 hw
  have h1 := lamT_ge x
  have h2 := lamT_sq (n := x.n) (T := x.t) (by linarith) hu
  have h3 := lamT_sq (n := x.n) (T := T) h0 hu
  have h4 := lamT_nonneg (n := x.n) (T := T) (u := x.u)
  have m : lamT x.n T x.u ≤ lamT x.n x.t x.u := by unfold lamT; gcongr
  refine ⟨by linarith, ?_⟩
  set a := lamT x.n x.t x.u
  set b := lamT x.n T x.u
  have h5 : (a - b) * (a + b) = 4 * ((x.t - T) * (x.t + T + x.u) / x.n) := by
    have : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    rw [this, h2, h3]; ring
  have h6 : (x.t - T) * (x.t + T + x.u) / x.n ≤ (x.t - T) * (x.t / x.w) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [div_le_div_iff₀ hn hw]; nlinarith
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h1
  have h7 : (a - b) * (x.t / √x.w) ≤ 4 * ((x.t - T) * (x.t / x.w)) := by
    refine le_trans ?_ ((h5.trans_le (by linarith)).trans' le_rfl)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [le_div_iff₀ hs]
  have e1 : (x.t : ℝ) / x.w = x.t / √x.w / √x.w := by rw [div_div, Real.mul_self_sqrt hw.le]
  rw [e1] at h7
  have q0 : 0 < (x.t : ℝ) / √x.w := by positivity
  have : (a - b) * √x.w * (x.t / √x.w) ≤ 4 * (x.t - T) * (x.t / √x.w) := by
    calc _ = (a - b) * (x.t / √x.w) * √x.w := by ring
      _ ≤ 4 * ((x.t - T) * (x.t / √x.w / √x.w)) * √x.w := by gcongr
      _ = _ := by field_simp
  exact le_of_mul_le_mul_right this q0

/-- the value at a pure width: `(t + u q) / √(n q (1 - q))` exceeds `λ_t` by `O(r² t / (w² √w))` -/
lemma width_value {r : ℕ} (x : Last.Data r) {m : ℝ} (hm : |m - x.w| ≤ r) (h1 : x.w / 2 ≤ m) (h2 : (x.n : ℝ) / 4 ≤ x.n - m)
    (hw : (x.t : ℝ) ≤ x.w) (hw1 : 1 ≤ x.w) :
    lamT x.n x.t x.u ≤ (x.t + x.u * m / x.n) / √(m * (1 - m / x.n)) ∧
      (x.t + x.u * m / x.n) / √(m * (1 - m / x.n)) ≤ lamT x.n x.t x.u + 3 * r ^ 2 / √x.w := by
  obtain ⟨hn, ht, hu, hw0, e⟩ := data_reals x
  have hs := Real.sqrt_pos.2 hw0
  have m0 : 0 < m := by linarith
  set q := m / x.n with hq
  have q0 : 0 < q := by positivity
  have q1 : q ≤ 3 / 4 := by rw [hq, div_le_iff₀ hn]; linarith
  have em : m = x.n * q := by rw [hq]; field_simp
  have L0 : 0 < √(m * (1 - q)) := Real.sqrt_pos.2 (mul_pos m0 (by linarith))
  have e1 := lamT_mul (n := x.n) (T := x.t) (u := x.u) (q := q) (by exact_mod_cast hn) (by linarith) hu q0.le (by linarith)
  rw [← em] at e1
  set A := (x.t : ℝ) * (1 - q)
  set B := (x.t + x.u : ℝ) * q
  have A0 : 0 ≤ A := mul_nonneg (by linarith) (by linarith)
  have B0 : 0 ≤ B := mul_nonneg (by linarith) q0.le
  have e2 : (x.t : ℝ) + x.u * m / x.n = A + B := by simp only [A, B, hq]; ring
  rw [e2]
  refine ⟨by rw [le_div_iff₀ L0, e1]; exact two_sqrt_le A0 B0, ?_⟩
  rw [div_le_iff₀ L0, add_mul, e1]
  have L1 : √x.w / 3 ≤ √(m * (1 - q)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt hw0.le]; nlinarith
  have h3 : (r : ℝ) ^ 2 ≤ 3 * r ^ 2 / √x.w * √(m * (1 - q)) := by
    calc (r : ℝ) ^ 2 = 3 * r ^ 2 / √x.w * (√x.w / 3) := by field_simp
      _ ≤ _ := by gcongr
  refine le_trans ?_ (add_le_add_right h3 _)
  have h4 : (A - B) ^ 2 ≤ r ^ 2 := by
    have : A - B = x.t * (x.w - m) / x.w := by
      have : (2 * x.t + x.u : ℝ) = x.n * x.t / x.w := by rw [← e]; field_simp
      have e3 : A - B = x.t - (2 * x.t + x.u) * q := by simp only [A, B]; ring
      rw [e3, this, hq]; field_simp
    rw [this, mul_div_right_comm, mul_pow, ← sq_abs (x.w - m), abs_sub_comm]
    have : ((x.t : ℝ) / x.w) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hw0).2 hw)
    calc _ ≤ 1 * (r : ℝ) ^ 2 := by gcongr
      _ = _ := one_mul _
  have h5 : 1 ≤ A + B := by
    have : A + B = x.t + x.u * q := by simp only [A, B]; ring
    rw [this]; nlinarith [mul_nonneg hu q0.le]
  have h6 : (A + B - 2 * √(A * B)) * (A + B) ≤ (A - B) ^ 2 := by
    have h7 := Real.sq_sqrt (mul_nonneg A0 B0)
    have h8 := two_sqrt_le A0 B0
    nlinarith [Real.sqrt_nonneg (A * B)]
  have h9 := two_sqrt_le A0 B0
  nlinarith

end Locate
