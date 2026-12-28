module

public import FixedProof.Scores.SizeA
public import FixedProof.Last.Weight
public import FixedProof.Last.WeightC

@[expose] public section

/-! Lemma 44: the weights of one rank for a `Cut`, and the size inequality for any integer valued cutoff in the clip. -/
open Finset

namespace Last.Sc
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the error of one rank at distance at most `i` from the cut -/
noncomputable def Er (m : ℕ) (h η i : ℝ) : ℝ := η * h * i + i ^ 3 / m ^ 2 + h ^ 2 * i ^ 2 + h * i ^ 3 / m + i / m

/-- the constant of Lemma 44 -/
noncomputable def Csz (r : ℕ) : ℝ := 10 ^ 7 * r ^ 4 * Real.exp (600 * r ^ 2)

/-- adding up the five errors -/
theorem combine {r X A B D G M e x y : ℝ} (hr : 1 ≤ r) (X1 : 1 ≤ X) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (D0 : 0 ≤ D) (G0 : 0 ≤ G) (M0 : 0 ≤ M)
    (B1 : B ≤ 1) (A2 : A ^ 2 ≤ D) (e1 : |e| ≤ 500 * r ^ 2 * (A + B)) (x2 : x ^ 2 ≤ 16 * r ^ 2 * D) (xy : |x| * y ≤ 12 * r ^ 2 * G) :
    |x| * y + |e| + 2 * X * (x ^ 2 + e ^ 2) ≤ 10 ^ 7 / 2 * r ^ 4 * X * (A + B + D + G + M) := by
  have B2 : B ^ 2 ≤ B := by nlinarith
  have e2 : e ^ 2 ≤ 500000 * r ^ 4 * (D + B) := by
    calc e ^ 2 = |e| ^ 2 := (sq_abs e).symm
      _ ≤ (500 * r ^ 2 * (A + B)) ^ 2 := by gcongr
      _ = 250000 * r ^ 4 * (A + B) ^ 2 := by ring
      _ ≤ 250000 * r ^ 4 * (2 * (D + B)) := by gcongr; nlinarith [sq_nonneg (A - B)]
      _ = _ := by ring
  have R2 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
  have RX : r ^ 4 ≤ r ^ 4 * X := le_mul_of_one_le_right (by positivity) X1
  have R2X := R2.trans RX
  have Z : 0 ≤ r ^ 4 * X := by positivity
  have t1 : |x| * y ≤ 12 * ((r ^ 4 * X) * G) := by
    calc _ ≤ _ := xy
      _ = 12 * (r ^ 2 * G) := by ring
      _ ≤ _ := by gcongr
  have t2 : |e| ≤ 500 * ((r ^ 4 * X) * (A + B)) := by
    calc _ ≤ _ := e1
      _ = 500 * (r ^ 2 * (A + B)) := by ring
      _ ≤ _ := by gcongr
  have t3 : 2 * X * (x ^ 2 + e ^ 2) ≤ 1000032 * ((r ^ 4 * X) * (D + B)) := by
    have : x ^ 2 ≤ 16 * r ^ 4 * (D + B) := x2.trans (by gcongr; linarith)
    calc _ ≤ 2 * X * (16 * r ^ 4 * (D + B) + 500000 * r ^ 4 * (D + B)) := by gcongr
      _ = _ := by ring
  have ZA := mul_nonneg Z A0
  have ZB := mul_nonneg Z B0
  have ZD := mul_nonneg Z D0
  have ZG := mul_nonneg Z G0
  have ZI := mul_nonneg Z M0
  have f1 : 10 ^ 7 / 2 * r ^ 4 * X * (A + B + D + G + M) = 5000000 * (r ^ 4 * X * A + r ^ 4 * X * B + r ^ 4 * X * D + r ^ 4 * X * G + r ^ 4 * X * M) := by ring
  rw [mul_add] at t2 t3
  rw [f1]
  linarith

theorem ratio_step (c : Cut r n t u d m K h η F) (hP : h * √(m : ℝ) ≤ 1) {i j e W : ℝ} (hi : 1 ≤ i) (hj : |j| ≤ i) (hi3 : i ^ 3 ≤ (m : ℝ) ^ 2)
    (hW : 0 < W) (he : |e| ≤ 500 * r ^ 2 * (η * h * |j| + |j| ^ 3 / m ^ 2))
    (hl : Real.log W = 2 * h * j / v r - lam r n m * j ^ 2 / (2 * m) + e) :
    |W - phi (lam r n m) (j / √(m : ℝ)) - 2 * h * j / v r| ≤ 10 ^ 7 / 2 * r ^ 4 * Real.exp (600 * r ^ 2) * Er m h η i := by
  have r3 := c.r3
  have m0 := c.m0'
  have h0 := c.hh
  have η0 := c.η0
  have hη := c.hη
  have l0 := c.lam_pos
  have l1 := c.lam_le
  have l2 := c.lam_ge
  have v0 := v_pos r3
  have v1 := v_inv_le r3
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr m0
  have P2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt m0.le
  have j0 := abs_nonneg j
  set x := 2 * h * j / v r with hx
  set y := lam r n m * j ^ 2 / (2 * m) with hy
  have y0 : 0 ≤ y := by positivity
  have xa : |x| ≤ 4 * r * (h * |j|) := by
    rw [hx, div_eq_mul_one_div, abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr v0), abs_of_pos h0, abs_two]
    calc _ ≤ 2 * h * |j| * (2 * r) := by gcongr
      _ = _ := by ring
  set q := |j| / √(m : ℝ) with hq
  have q0 : 0 ≤ q := by positivity
  have hjq : |j| = q * √(m : ℝ) := by rw [hq]; field_simp
  have hjh : h * |j| ≤ q := by rw [hjq]; nlinarith
  have yq : (r : ℝ) / 2 * q ^ 2 ≤ y := by
    have : y = lam r n m / 2 * q ^ 2 := by rw [hy, hq, div_pow, P2, sq_abs]; field_simp
    rw [this]; gcongr
  have c3 : |j| ^ 3 / (m : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact (pow_le_pow_left₀ j0 hj 3).trans hi3
  have η1 : η * h * |j| ≤ η * q := by rw [mul_assoc]; gcongr
  have small : |x| + |e| ≤ y + 600 * r ^ 2 := by
    have a1 : |e| ≤ 500 * r ^ 2 * (η * q + 1) := he.trans (by gcongr)
    have a2 : 500 * (r : ℝ) ^ 2 * (η * q + 1) ≤ 5 * r * q + 500 * r ^ 2 := by
      have : (r : ℝ) * η * (500 * r * q) ≤ 1 / 100 * (500 * r * q) := by gcongr
      nlinarith
    have a3 : 4 * r * (h * |j|) ≤ 4 * r * q := by gcongr
    have a4 : 9 * (r : ℝ) * q ≤ r / 2 * q ^ 2 + 100 * r ^ 2 := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ r) (sq_nonneg (q - 9))]
    linarith
  have hW' : W = Real.exp (x - y + e) := by rw [← hl, Real.exp_log hW]
  have hph : phi (lam r n m) (j / √(m : ℝ)) = Real.exp (-y) := by
    unfold phi; rw [div_pow, P2]; congr 2; rw [hy]; field_simp
  rw [hW', hph]
  refine (ratio_expand y0 small).trans ?_
  have i0 : 0 < i := by linarith
  have ηle : η ≤ 1 := by have := c.η1; linarith
  have xi : |x| ≤ 4 * r * (h * i) := xa.trans (by gcongr)
  refine combine (r := r) (X := Real.exp (600 * (r : ℝ) ^ 2)) (A := η * h * i) (B := i ^ 3 / (m : ℝ) ^ 2) (D := h ^ 2 * i ^ 2) (G := h * i ^ 3 / m)
    (M := i / m) (by linarith) (Real.one_le_exp (by positivity)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    ((div_le_one (by positivity)).mpr hi3) ?_ (he.trans (by gcongr)) ?_ ?_
  · calc (η * h * i) ^ 2 = η ^ 2 * (h ^ 2 * i ^ 2) := by ring
      _ ≤ 1 * (h ^ 2 * i ^ 2) := by gcongr; exact pow_le_one₀ η0.le ηle
      _ = _ := one_mul _
  · calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ (4 * r * (h * i)) ^ 2 := by gcongr
      _ = _ := by ring
  · have h1 : y ≤ 3 * r * (i ^ 2 / m) := by
      have : j ^ 2 ≤ i ^ 2 := by rw [← sq_abs j]; gcongr
      calc y ≤ 6 * r * i ^ 2 / (2 * m) := by rw [hy]; gcongr
        _ = _ := by ring
    calc _ ≤ 4 * r * (h * i) * (3 * r * (i ^ 2 / m)) := by gcongr
      _ = _ := by ring

end Last.Sc
