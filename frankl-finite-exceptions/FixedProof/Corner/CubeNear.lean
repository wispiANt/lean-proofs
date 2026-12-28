module

public import FixedProof.LargeT.Near
public import FixedProof.Corner.CubeHit

@[expose] public section

/-! The numbers of Proposition 19: shares `x = K/m`, `y = (d-K)/(n-m)` close to `1/r - h`, `1/r + h`. -/
open Finset
namespace Corner.Cube
open LargeT

/-- the situation of Proposition 19 with explicit smallness `ε` and largeness `A` -/
structure Near (r n t d m K : ℕ) (h ε A x y : ℝ) : Prop where
  r3 : 3 ≤ r
  h0 : 0 < h
  h1 : h ≤ ε
  mK : m = t + r * K
  mn : m < n
  Kd : K ≤ d
  xm : x * m = K
  ym : y * (n - m) = d - K
  hx : |1 / r - x - h| ≤ ε * h
  hy : |y - 1 / r - h| ≤ ε * h
  mm : (m:ℝ) ≤ 4 * (n - m)
  a1 : A ≤ m * h ^ 2
  a2 : A * Real.log m ≤ m * h ^ 2

namespace Near
variable {r n t d m K : ℕ} {h ε A x y : ℝ}

/-- `θ = 5 h r² / (r - 1)`, that is `2.5 L` up to a factor near `1` -/
noncomputable def th (r : ℕ) (h : ℝ) : ℝ := 5 * h * r ^ 2 / (r - 1)

theorem basic (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) :
    (3:ℝ) ≤ r ∧ r * h ≤ 1 / 10000 ∧ ε ≤ 1 / 10000 ∧ h ≤ 1 / 30000 ∧
    r * h * (1 - 1 / 1000) ≤ 1 - r * x ∧ r * h * (1 - 1 / 1000) ≤ r * y - 1 ∧
    1 / r - x ≤ h * (1 + 1 / 1000) ∧ y - 1 / r ≤ h * (1 + 1 / 1000) ∧ 0 < 1 / (r:ℝ) ∧ 1 / (r:ℝ) ≤ 1 / 3 ∧ x < 1 / r ∧ 1 / r < y := by
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast P.r3
  have r0 : (0:ℝ) < r := by linarith
  have h0 := P.h0
  have e1 : ε * r ≤ 1 / 10000 := by
    rw [le_div_iff₀ (by positivity)] at he; linarith
  have e0 : 0 < ε := h0.trans_le P.h1
  have e2 : ε ≤ 1 / 10000 := by nlinarith
  have hr : r * h ≤ 1 / 10000 := by have := mul_le_mul_of_nonneg_left P.h1 r0.le; linarith
  have h3 : h ≤ 1 / 30000 := by nlinarith
  have eh : ε * h ≤ h * (1 / 1000) := by have := mul_le_mul_of_nonneg_right e2 h0.le; linarith
  obtain ⟨x1, x2⟩ := abs_le.mp P.hx
  obtain ⟨y1, y2⟩ := abs_le.mp P.hy
  have q : (r:ℝ) * (1 / r) = 1 := by field_simp
  have q0 : 0 < 1 / (r:ℝ) := by positivity
  have q3 : 1 / (r:ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  refine ⟨r3, hr, e2, h3, ?_, ?_, by linarith, by linarith, q0, q3, by linarith, by linarith⟩
  · have := mul_le_mul_of_nonneg_left (show h * (1 - 1 / 1000) ≤ 1 / r - x by linarith) r0.le
    rw [mul_sub (r:ℝ) (1 / r), q] at this; linarith
  · have := mul_le_mul_of_nonneg_left (show h * (1 - 1 / 1000) ≤ y - 1 / r by linarith) r0.le
    rw [mul_sub (r:ℝ) y, q] at this; linarith

theorem range (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) :
    1 / (2 * (r:ℝ)) ≤ x ∧ x ≤ 1 - 1 / (2 * (r:ℝ)) ∧ 1 / (2 * (r:ℝ)) ≤ y ∧ y ≤ 1 - 1 / (2 * (r:ℝ)) := by
  obtain ⟨r3, hr, -, h3, -, -, x1, y1, q0, q3, x2, y2⟩ := P.basic he
  have e : 1 / (2 * (r:ℝ)) = 1 / r / 2 := by field_simp
  have h5 : h ≤ 1 / r / 10000 := by
    rw [div_div, le_div_iff₀ (by positivity)]; linarith
  rw [e]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem th_bd (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) :
    0 < th r h ∧ th r h ≤ 15 / 2 * (r * h) ∧ th r h ≤ 1 / 1000 ∧ 5 * (r * h) ≤ th r h := by
  obtain ⟨r3, hr, -, h3, -⟩ := P.basic he
  have h0 := P.h0
  have r1 : (0:ℝ) < r - 1 := by linarith
  have a : th r h ≤ 15 / 2 * (r * h) := by
    unfold th; rw [div_le_iff₀ r1]
    have : 0 ≤ r * h * (r - 3) := mul_nonneg (by positivity) (by linarith)
    linarith
  refine ⟨by unfold th; positivity, a, by linarith, ?_⟩
  unfold th; rw [le_div_iff₀ r1]
  have : 0 ≤ (r:ℝ) * h := by positivity
  linarith

/-- the drift inequality in the inner part -/
theorem drift_in (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) :
    1 - x + x * Real.exp (th r h) ≤ Real.exp (th r h * (1 - (r - 1) * (x + h / 100)) - th r h * h / 100) := by
  obtain ⟨r3, hr, -, h3, x1, -, -, -, q0, q3, x2, -⟩ := P.basic he
  obtain ⟨t0, t1, t2, -⟩ := P.th_bd he
  obtain ⟨x3, x4, -, -⟩ := P.range he
  have h0 := P.h0
  have c0 : 0 < 1 / (2 * (r:ℝ)) := by positivity
  refine (one_label3 (by linarith) (by linarith) (by rw [abs_of_pos t0]; linarith)).trans (Real.exp_le_exp.mpr ?_)
  rw [abs_of_pos t0]
  have key : th r h / 8 + th r h ^ 2 + h / 100 + (r - 1) * (h / 100) ≤ 1 - r * x := by
    have : th r h ^ 2 ≤ 1 / 1000 * (15 / 2 * (r * h)) := by
      rw [sq]; exact mul_le_mul t2 t1 t0.le (by norm_num)
    have : h ≤ r * h := le_mul_of_one_le_left h0.le (by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left key t0.le
  linarith

/-- the drift inequality in the outer part -/
theorem drift_out (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) :
    1 - y + y * Real.exp (-th r h) ≤ Real.exp (-(th r h * (1 - (r - 1) * (y - h / 100))) - th r h * h / 100) := by
  obtain ⟨r3, hr, -, h3, -, x1, -, -, q0, q3, x2, -⟩ := P.basic he
  obtain ⟨t0, t1, t2, -⟩ := P.th_bd he
  obtain ⟨-, -, x3, x4⟩ := P.range he
  have h0 := P.h0
  have c0 : 0 < 1 / (2 * (r:ℝ)) := by positivity
  refine (one_label3 (by linarith) (by linarith) (by rw [abs_neg, abs_of_pos t0]; linarith)).trans (Real.exp_le_exp.mpr ?_)
  rw [abs_neg, abs_of_pos t0]
  have key : th r h / 8 + th r h ^ 2 + h / 100 + (r - 1) * (h / 100) ≤ r * y - 1 := by
    have : th r h ^ 2 ≤ 1 / 1000 * (15 / 2 * (r * h)) := by
      rw [sq]; exact mul_le_mul t2 t1 t0.le (by norm_num)
    have : h ≤ r * h := le_mul_of_one_le_left h0.le (by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left key t0.le
  linarith

/-- the odds -/
theorem odds (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) :
    0 ≤ y * (1 - x) / (x * (1 - y)) ∧ y * (1 - x) / (x * (1 - y)) ≤ Real.exp (11 / 25 * th r h) := by
  obtain ⟨r3, hr, -, h3, -, -, x1, y1, q0, q3, x2, y2⟩ := P.basic he
  obtain ⟨x3, x4, y3, y4⟩ := P.range he
  have h0 := P.h0
  have c0 : 0 < 1 / (2 * (r:ℝ)) := by positivity
  have x0 : 0 < x := by linarith
  have y0 : 0 < 1 - y := by linarith
  have r0 : (0:ℝ) < r := by linarith
  have r1 : (0:ℝ) < r - 1 := by linarith
  have yp : 0 < y := by linarith
  have xp : 0 < 1 - x := by linarith
  refine ⟨by positivity, ?_⟩
  have h5 : h ≤ 1 / r / 10000 := by
    rw [div_div, le_div_iff₀ (by positivity)]; linarith
  have e1 : y / x ≤ Real.exp ((y - x) / x) := by
    have := Real.add_one_le_exp ((y - x) / x)
    have e : (y - x) / x + 1 = y / x := by field_simp; ring
    rwa [e] at this
  have e2 : (1 - x) / (1 - y) ≤ Real.exp ((y - x) / (1 - y)) := by
    have := Real.add_one_le_exp ((y - x) / (1 - y))
    have e : (y - x) / (1 - y) + 1 = (1 - x) / (1 - y) := by field_simp; ring
    rwa [e] at this
  have d1 : y - x ≤ 2 * h * (1 + 1 / 1000) := by linarith
  have a1 : (y - x) / x ≤ 2 * h * (11 / 10) * r := by
    rw [div_le_iff₀ x0]
    have : 1 - 1 / 1000 ≤ r * x := by
      have := mul_le_mul_of_nonneg_left (show 1 / r - h * (1 + 1 / 1000) ≤ x by linarith) r0.le
      rw [mul_sub, mul_one_div_cancel r0.ne'] at this; linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * h * (11 / 10) by positivity)
    linarith
  have a2 : (y - x) / (1 - y) ≤ 2 * h * (11 / 10) * (r / (r - 1)) := by
    rw [div_le_iff₀ y0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ r1]
    have : (r - 1) * (1 - 1 / 1000) ≤ r * (1 - y) := by
      have := mul_le_mul_of_nonneg_left (show y ≤ 1 / r + h * (1 + 1 / 1000) by linarith) r0.le
      rw [mul_add, mul_one_div_cancel r0.ne'] at this; linarith
    have h6 := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * h * (11 / 10) by positivity)
    have h7 := mul_le_mul_of_nonneg_right d1 r1.le
    have : 0 ≤ h * (r - 1) := by positivity
    linarith
  calc y * (1 - x) / (x * (1 - y)) = y / x * ((1 - x) / (1 - y)) := by field_simp
    _ ≤ Real.exp ((y - x) / x) * Real.exp ((y - x) / (1 - y)) := mul_le_mul e1 e2 (by positivity) (by positivity)
    _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have : 2 * h * (11 / 10) * r + 2 * h * (11 / 10) * (r / (r - 1)) = 11 / 25 * th r h := by
          unfold th; field_simp; ring
        linarith

theorem sizes (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) (hA : 1 ≤ A) :
    0 < (m:ℝ) ∧ 1 / h ≤ h * m ∧ m ≤ 4 * (n - m) ∧ d - K ≤ n - m ∧ (t:ℝ) = m * (1 - r * x) := by
  obtain ⟨r3, hr, -, h3, -⟩ := P.basic he
  obtain ⟨-, -, y3, y4⟩ := P.range he
  have h0 := P.h0
  have c0 : 0 < 1 / (2 * (r:ℝ)) := by positivity
  have m0 : 0 < (m:ℝ) := by
    by_contra hcon
    have : (m:ℝ) * h ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) (by positivity)
    linarith [P.a1]
  have mn := P.mn
  have nm : (((n - m : ℕ) : ℕ) : ℝ) = n - m := Nat.cast_sub mn.le
  refine ⟨m0, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ h0]; linarith [P.a1]
  · have := P.mm; rw [← nm] at this; exact_mod_cast this
  · have h4 : (0:ℝ) ≤ n - m := by rw [← nm]; positivity
    have h5 : y * (n - m) ≤ 1 * (n - m) := mul_le_mul_of_nonneg_right (by linarith) h4
    rw [P.ym, one_mul, ← nm, ← Nat.cast_sub P.Kd] at h5
    exact_mod_cast h5
  · have h6 : (m:ℝ) = t + r * K := by exact_mod_cast P.mK
    have h7 := P.xm
    linear_combination (r:ℝ) * h7 - h6

theorem step_down {r h m N x y i U V : ℝ} (r3 : 3 ≤ r) (h0 : 0 < h) (hr : r * h ≤ 1 / 10000) (h3 : h ≤ 1 / 30000) (m0 : 0 < m)
    (N0 : 0 < N) (q3 : 1 / r ≤ 1 / 3) (x1 : 1 / r - x ≤ h * (1 + 1 / 1000)) (x2 : x < 1 / r) (y1 : y - 1 / r ≤ h * (1 + 1 / 1000))
    (y2 : 1 / r < y) (i0 : 0 ≤ i) (im : i ≤ h * m) (iN : i ≤ 4 * (h * N)) (yN : 0 ≤ y * N) (U0 : 0 ≤ U) (V0 : 0 ≤ V)
    (hrec : U * ((x * m - i + 1) * (N - y * N - i + 1)) = V * ((m - (x * m - i)) * (y * N + i))) :
    Real.exp (-(36 * r * h)) * U ≤ V := by
  have r0 : 0 < r := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / r := ⟨_, rfl⟩
  have rq : r * q = 1 := by rw [hq]; field_simp
  rw [← hq] at q3 x1 x2 y1 y2
  have q0 : 0 < q := by rw [hq]; positivity
  have qh : q * (r * h) = h := by linear_combination h * rq
  have q1 : 0 < 1 - q := by linarith
  have qh' : 2 / 3 * h ≤ (1 - q) * h := mul_le_mul_of_nonneg_right (by linarith) h0.le
  have f1 : m - (x * m - i) ≤ m * ((1 - q) * (1 + 4 * h)) := by
    have : m * (1 - x + h) ≤ m * ((1 - q) * (1 + 4 * h)) := mul_le_mul_of_nonneg_left (by linarith) m0.le
    linarith
  have f2 : y * N + i ≤ N * (q * (1 + 6 * (r * h))) := by
    have : N * (y + 4 * h) ≤ N * (q * (1 + 6 * (r * h))) := mul_le_mul_of_nonneg_left (by linarith) N0.le
    linarith
  have f3 : m * (q * (1 - 3 * (r * h))) ≤ x * m - i + 1 := by
    have : m * (q * (1 - 3 * (r * h))) ≤ m * (x - h) := mul_le_mul_of_nonneg_left (by linarith) m0.le
    linarith
  have f4 : N * ((1 - q) * (1 - 9 * h)) ≤ N - y * N - i + 1 := by
    have : N * ((1 - q) * (1 - 9 * h)) ≤ N * (1 - y - 4 * h) := mul_le_mul_of_nonneg_left (by linarith) N0.le
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = m * N * q * (1 - q) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have p1 : 0 < 1 - 3 * (r * h) := by linarith
  have p2 : 0 < 1 - 9 * h := by linarith
  have rh : 0 ≤ r * h := by positivity
  have g1 : V * ((m - (x * m - i)) * (y * N + i)) ≤ V * (M * ((1 + 4 * h) * (1 + 6 * (r * h)))) := by
    refine mul_le_mul_of_nonneg_left ?_ V0
    refine (mul_le_mul f1 f2 (by linarith) (by positivity)).trans (le_of_eq (by rw [hM]; ring))
  have g2 : U * (M * ((1 - 9 * h) * (1 - 3 * (r * h)))) ≤ U * ((x * m - i + 1) * (N - y * N - i + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ U0
    refine le_trans (le_of_eq (by rw [hM]; ring)) (mul_le_mul f3 f4 (by positivity) (le_trans (by positivity) f3))
  have g3 : U * ((1 - 9 * h) * (1 - 3 * (r * h))) ≤ V * ((1 + 4 * h) * (1 + 6 * (r * h))) := by
    refine le_of_mul_le_mul_left ?_ M0
    linarith
  have g4 : Real.exp (-(36 * r * h)) * ((1 + 4 * h) * (1 + 6 * (r * h))) ≤ (1 - 9 * h) * (1 - 3 * (r * h)) := by
    have hh : 3 * h ≤ r * h := mul_le_mul_of_nonneg_right r3 h0.le
    have h7 : Real.exp (-(36 * r * h)) ≤ 1 / (1 + 36 * (r * h)) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (36 * r * h)])
    have h8 : (1 + 4 * h) * (1 + 6 * (r * h)) ≤ (1 + 36 * (r * h)) * ((1 - 9 * h) * (1 - 3 * (r * h))) := by
      obtain ⟨u, hu⟩ : ∃ u, u = r * h := ⟨_, rfl⟩
      rw [← hu] at hh hr rh ⊢
      have k0 : h * u ≤ 1 / 30000 * u := mul_le_mul_of_nonneg_right h3 rh
      have k0' : 0 ≤ h * u := mul_nonneg h0.le rh
      have k00 : u * u ≤ 1 / 10000 * u := mul_le_mul_of_nonneg_right hr rh
      have k1 : (1 + 4 * h) * (1 + 6 * u) ≤ 1 + 8 * u := by linarith
      have k2 : 1 - 6 * u ≤ (1 - 9 * h) * (1 - 3 * u) := by linarith
      have k3 : 1 + 8 * u ≤ (1 + 36 * u) * (1 - 6 * u) := by linarith
      exact k1.trans (k3.trans (mul_le_mul_of_nonneg_left k2 (by linarith)))
    calc _ ≤ 1 / (1 + 36 * (r * h)) * ((1 + 36 * (r * h)) * ((1 - 9 * h) * (1 - 3 * (r * h)))) :=
          mul_le_mul h7 h8 (by positivity) (by positivity)
      _ = _ := by rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
  refine le_of_mul_le_mul_right ?_ (show 0 < (1 + 4 * h) * (1 + 6 * (r * h)) by positivity)
  calc _ = U * (Real.exp (-(36 * r * h)) * ((1 + 4 * h) * (1 + 6 * (r * h)))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left g4 U0).trans g3

/-- the layers just below the cap are comparable to it -/
theorem low_layers (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) (hA : 1 ≤ A)
    {l : ℕ} (hl : l * h ≤ 1) : l < K ∧ d - (K - l) < n - m ∧
    Real.exp (-(36 * r * (l * h))) * (layer n d m K).card ≤ (layer n d m (K - l)).card := by
  obtain ⟨r3, hr, -, h3, -, -, x1, y1, q0, q3, x2, y2⟩ := P.basic he
  obtain ⟨m0, hm, mm, dK, -⟩ := P.sizes he hA
  obtain ⟨x3, x4, y3, y4⟩ := P.range he
  have h0 := P.h0
  have mn := P.mn
  have Kd := P.Kd
  have nm : (((n - m : ℕ) : ℕ) : ℝ) = n - m := Nat.cast_sub mn.le
  have c0 : 0 < 1 / (2 * (r:ℝ)) := by positivity
  have xm := P.xm; have ym := P.ym; have mm' := P.mm
  have r0 : (0:ℝ) < r := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = n - m := ⟨_, rfl⟩
  rw [← hN] at ym mm' nm
  have N0 : 0 < N := by linarith
  have h5 : h ≤ 1 / r / 10000 := by
    rw [div_div, le_div_iff₀ (by positivity)]; linarith
  have hmN : h * m ≤ 4 * (h * N) := by have := mul_le_mul_of_nonneg_left mm' h0.le; linarith
  have e2r : 1 / (2 * (r:ℝ)) = 1 / r / 2 := by field_simp
  have big : ∀ i : ℕ, i * h ≤ 1 → (i:ℝ) ≤ h * m ∧ i < K ∧ d - (K - i) < n - m := fun i hi => by
    have h6 : (i:ℝ) ≤ h * m := ((le_div_iff₀ h0).mpr hi).trans hm
    have h7 : i < K := by
      have : (i:ℝ) < K := by
        rw [← xm]; refine h6.trans_lt (mul_lt_mul_of_pos_right ?_ m0); linarith
      exact_mod_cast this
    refine ⟨h6, h7, ?_⟩
    have : ((d - (K - i) : ℕ) : ℝ) < ((n - m : ℕ) : ℝ) := by
      rw [nm, Nat.cast_sub (by omega), Nat.cast_sub h7.le]
      have h8 : y * N + 4 * (h * N) < 1 * N := by
        have : (y + 4 * h) * N < 1 * N := mul_lt_mul_of_pos_right (by linarith) N0
        linarith
      linarith
    exact_mod_cast this
  refine ⟨(big l hl).2.1, (big l hl).2.2, ?_⟩
  induction l with
  | zero => simp
  | succ l ih =>
    have hl' : (l:ℝ) * h ≤ 1 := by push_cast at hl; nlinarith
    have ih := ih hl'
    obtain ⟨b1, b2, b3⟩ := big (l + 1) hl
    obtain ⟨k, hk⟩ : ∃ k, K = k + (l + 1) := ⟨K - (l + 1), by omega⟩
    rw [show K - l = k + 1 by omega] at ih
    rw [show K - (l + 1) = k by omega]
    have hKm : K ≤ m := by
      have : (K:ℝ) ≤ m := by rw [← xm]; exact mul_le_of_le_one_left m0.le (by linarith)
      exact_mod_cast this
    have hrec := layer_rec (n := n) (d := d) (m := m) (j := k) mn.le (by omega) (by omega) (by omega)
    obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (layer n d m (k + 1)).card := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (layer n d m k).card := ⟨_, rfl⟩
    rw [← hU] at ih; rw [← hU, ← hV] at hrec; rw [← hV]
    have U0 : 0 ≤ U := by rw [hU]; positivity
    have V0 : 0 ≤ V := by rw [hV]; positivity
    have kK : (k:ℝ) = K - ((l + 1 : ℕ) : ℝ) := by rw [hk]; push_cast; ring
    obtain ⟨i, hi⟩ : ∃ i : ℝ, i = ((l + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hi] at kK b1
    have i0 : 0 ≤ i := by rw [hi]; positivity
    have g5 : Real.exp (-(36 * r * h)) * U ≤ V := by
      refine step_down (x := x) (y := y) (i := i) r3 h0 hr h3 m0 N0 q3 x1 x2 y1 y2 i0 b1 (b1.trans hmN) (mul_nonneg (by linarith) N0.le) U0 V0 ?_
      have e1 : (n:ℝ) - m - d + (x * m - i) + 1 = N - y * N - i + 1 := by rw [xm, ← hN]; linarith
      have e2 : (d:ℝ) - (x * m - i) = y * N + i := by rw [xm]; linarith
      rw [kK, ← xm, e1, e2] at hrec
      exact hrec
    calc _ = Real.exp (-(36 * r * h)) * (Real.exp (-(36 * r * (l * h))) * (layer n d m K).card) := by
          rw [show -(36 * (r:ℝ) * (((l + 1 : ℕ) : ℝ) * h)) = -(36 * r * h) + -(36 * r * (l * h)) by push_cast; ring, Real.exp_add, mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans g5

end Near
end Corner.Cube
