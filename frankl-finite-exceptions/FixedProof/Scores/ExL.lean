module

public import FixedProof.Scores.ExK
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-! # The size of the error of Lemma 45, steps (1) and (2) -/

open Finset
open scoped BigOperators Classical

namespace Last

theorem har_le {N : ℕ} {m : ℝ} (hm : 3 ≤ m) (h : (N : ℝ) ≤ m) : har N ≤ 2 * Real.log m := by
  have e : har N = (harmonic N : ℝ) := by
    unfold har harmonic; push_cast
    exact sum_congr rfl fun i _ => by rw [one_div, add_comm]
  have l1 : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  rcases Nat.eq_zero_or_pos N with rfl | h0
  · simp only [har, range_zero, sum_empty]; linarith
  have h1 := harmonic_le_one_add_log N
  have h2 : Real.log N ≤ Real.log m := Real.log_le_log (by exact_mod_cast h0) h
  rw [e]; linarith

theorem rfr_num {a s k D m r : ℝ} (hr : 3 ≤ r) (hD : 0 < D) (hm : 0 < m) (a0 : 0 ≤ a) (ha : a ≤ 2 ^ 15 * r ^ 5 * D / m) (s0 : 0 ≤ s)
    (hs : s ≤ 2 ^ 22 * r ^ 6 * D ^ 2 / m) (hk : m / (16 * r) ≤ k) : rfr a s k k ≤ 2 ^ 17 * r ^ 5 * D / m := by
  unfold rfr
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := pow_le_pow_left₀ a0 ha 2
  have h2 : 1 / k ≤ 16 * r / m := by
    have := one_div_le_one_div_of_le (by positivity) hk
    rwa [one_div_div] at this
  have h3 : 5 * (1 / k + 1 / k) * s ≤ 5 * (16 * r / m + 16 * r / m) * (2 ^ 22 * r ^ 6 * D ^ 2 / m) := by gcongr
  have e1 : 5 * (16 * r / m + 16 * r / m) * (2 ^ 22 * r ^ 6 * D ^ 2 / m) = 160 * 2 ^ 22 * r ^ 7 * (D ^ 2 / m ^ 2) := by field_simp; ring
  have e2 : (2 ^ 15 * r ^ 5 * D / m) ^ 2 = 2 ^ 30 * r ^ 10 * (D ^ 2 / m ^ 2) := by ring
  have e3 : (2 ^ 17 * r ^ 5 * D / m) ^ 2 = 2 ^ 34 * r ^ 10 * (D ^ 2 / m ^ 2) := by ring
  rw [e1] at h3
  rw [e2] at h1
  rw [e3]
  have q0 : 0 ≤ D ^ 2 / m ^ 2 := by positivity
  have r7 : r ^ 7 ≤ r ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_right r7 q0
  have h5 : 0 ≤ r ^ 10 * (D ^ 2 / m ^ 2) := by positivity
  norm_num at h1 h3 ⊢
  linarith

/-- the third term of `err45` -/
theorem log_num {s q B D m r L l δ : ℝ} (hr : 3 ≤ r) (hD : 1 ≤ D) (hm : 1 ≤ m) (s0 : 0 ≤ s) (hs : s ≤ 2 ^ 22 * r ^ 6 * D ^ 2 / m) (q0 : 0 ≤ q)
    (hq : q ≤ 2 ^ 17 * r ^ 5 * D / m) (hB0 : 0 ≤ B) (hB : B ≤ r * L) (hl : 0 ≤ l) (δ0 : 0 ≤ δ) (h1 : D * l ≤ δ * √m) (h2 : L * D * l ≤ δ * m) :
    2 * l * √(s + 2 * B * (4 * √s * q)) ≤ 2 ^ 18 * r ^ 5 * δ := by
  have m0 : 0 < m := by linarith
  have rm := Real.sqrt_pos.2 m0
  have rm2 : √m ^ 2 = m := Real.sq_sqrt m0.le
  have L0 : 0 ≤ L := by by_contra h; nlinarith
  have a1 : √s ≤ 2 ^ 11 * r ^ 3 * D / √m := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hs.trans (le_of_eq ?_)⟩
    rw [div_pow, rm2]; ring
  have a2 : s + 2 * B * (4 * √s * q) ≤ 2 ^ 22 * r ^ 6 * D ^ 2 / m + 2 * (r * L) * (4 * (2 ^ 11 * r ^ 3 * D / √m) * (2 ^ 17 * r ^ 5 * D / m)) := by gcongr
  have a3 : (2 * l) ^ 2 * (s + 2 * B * (4 * √s * q)) ≤ (2 ^ 18 * r ^ 5 * δ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left a2 (sq_nonneg _)).trans ?_
    set x := D * l / √m with hx
    set y := L * D * l / m with hy
    have x0 : 0 ≤ x := by positivity
    have y0 : 0 ≤ y := by positivity
    have x1 : x ≤ δ := by rw [hx, div_le_iff₀ rm]; exact h1
    have y1 : y ≤ δ := by rw [hy, div_le_iff₀ m0]; exact h2
    have e : (2 * l) ^ 2 * (2 ^ 22 * r ^ 6 * D ^ 2 / m + 2 * (r * L) * (4 * (2 ^ 11 * r ^ 3 * D / √m) * (2 ^ 17 * r ^ 5 * D / m))) =
        2 ^ 24 * r ^ 6 * x ^ 2 + 2 ^ 33 * r ^ 9 * (x * y) := by
      have : x ^ 2 = D ^ 2 * l ^ 2 / m := by rw [hx, div_pow, rm2]; ring
      rw [this, hx, hy]; field_simp; ring
    rw [e]
    have x2 : x ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ x0 x1 2
    have xy : x * y ≤ δ ^ 2 := by rw [sq]; exact mul_le_mul x1 y1 y0 δ0
    have r6 : r ^ 6 ≤ r ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have r9 : r ^ 9 ≤ r ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have t1 : r ^ 6 * x ^ 2 ≤ r ^ 10 * δ ^ 2 := mul_le_mul r6 x2 (sq_nonneg _) (by positivity)
    have t2 : r ^ 9 * (x * y) ≤ r ^ 10 * δ ^ 2 := mul_le_mul r9 xy (by positivity) (by positivity)
    have t3 : 0 ≤ r ^ 10 * δ ^ 2 := by positivity
    have e2 : (2 ^ 18 * r ^ 5 * δ) ^ 2 = 2 ^ 36 * (r ^ 10 * δ ^ 2) := by ring
    rw [e2]
    norm_num
    linarith
  have a4 := Real.sqrt_le_sqrt a3
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at a4

/-- **the error of steps (1) and (2)** -/
theorem err45_le {E x a s a₁ s₁ y ρ D m r L δ : ℝ} {B : ℤ} {k : ℕ} (hr : 3 ≤ r) (hD : 1 ≤ D) (hm : 3 ≤ m) (δ0 : 0 ≤ δ) (hρ : 0 < ρ)
    (a0 : 0 ≤ a) (ha : a ≤ 2 ^ 15 * r ^ 5 * D / m) (s0 : 0 ≤ s) (hs : s ≤ 2 ^ 22 * r ^ 6 * D ^ 2 / m)
    (a0' : 0 ≤ a₁) (ha' : a₁ ≤ 2 ^ 15 * r ^ 5 * D / m) (s0' : 0 ≤ s₁) (hs' : s₁ ≤ 2 ^ 22 * r ^ 6 * D ^ 2 / m) (hk : m / (16 * r) ≤ k)
    (hB0 : 0 ≤ B) (hB : (B : ℝ) ≤ r * L) (hBm : 2 * (B : ℝ) ≤ m) (h1 : D * Real.log m ≤ δ * √m) (h2 : L * D * Real.log m ≤ δ * m)
    (hE : E ≤ δ) (hx : x ≤ (2 ^ 5 * r ^ 2) ^ 2 * δ) (hy : y ≤ 2) :
    err45 E x a s a₁ s₁ y ρ B k ≤ 28 * δ + 2 ^ 9 * r ^ 2 * √δ + 2 ^ 24 * r ^ 6 * δ + 2 ^ 22 * (ρ + 1) * r ^ 5 * δ + 4 / ρ ^ 2 := by
  have m0 : 0 < m := by linarith
  have l1 : 1 ≤ Real.log m := by rw [Real.le_log_iff_exp_le m0]; linarith [Real.exp_one_lt_d9]
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast hB0
  have q1 := rfr_num hr (by linarith) m0 a0 ha s0 hs hk
  have q2 := rfr_num hr (by linarith) m0 a0' ha' s0' hs' hk
  have q0 : 0 ≤ rfr a s k k := Real.sqrt_nonneg _
  have q0' : 0 ≤ rfr a₁ s₁ k k := Real.sqrt_nonneg _
  have b1 := log_num hr hD (by linarith) s0 hs q0 q1 B0 hB (by linarith) δ0 h1 h2
  have hN : har (2 * B).toNat ≤ 2 * Real.log m := har_le hm (by
    have : (((2 * B).toNat : ℕ) : ℤ) = 2 * B := Int.toNat_of_nonneg (by linarith)
    have : (((2 * B).toNat : ℕ) : ℝ) = 2 * B := by exact_mod_cast this
    rw [this]; exact hBm)
  have b2 := (mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg (s + 2 * B * (4 * √s * rfr a s k k)))).trans b1
  have L0 : 0 ≤ L := by by_contra h; nlinarith
  have b3 : 8 * B * rfr a₁ s₁ k k ≤ 2 ^ 20 * r ^ 6 * δ := by
    have y1 : L * D / m ≤ δ := by rw [div_le_iff₀ m0]; refine le_trans ?_ h2; exact le_mul_of_one_le_right (by positivity) l1
    calc 8 * B * rfr a₁ s₁ k k ≤ 8 * (r * L) * (2 ^ 17 * r ^ 5 * D / m) := by gcongr
      _ = 2 ^ 20 * r ^ 6 * (L * D / m) := by ring
      _ ≤ _ := by gcongr
  have b4 : √x ≤ 2 ^ 5 * r ^ 2 * √δ := by
    refine (Real.sqrt_le_sqrt hx).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have b5 : 2 * (y / ρ ^ 2) ≤ 4 / ρ ^ 2 := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have b6 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 14 * (ρ + 1))
  unfold err45
  have c1 : 0 ≤ r ^ 2 * √δ := by positivity
  have c2 : 0 ≤ r ^ 6 * δ := by positivity
  have c3 : 0 ≤ (ρ + 1) * r ^ 5 * δ := by positivity
  have e6 : 14 * (ρ + 1) * (2 ^ 18 * r ^ 5 * δ) = 14 * 2 ^ 18 * ((ρ + 1) * r ^ 5 * δ) := by ring
  rw [e6] at b6
  have e7 : 2 ^ 22 * (ρ + 1) * r ^ 5 * δ = 2 ^ 22 * ((ρ + 1) * r ^ 5 * δ) := by ring
  rw [e7]
  norm_num at b3 b4 b6 ⊢
  linarith

end Last
