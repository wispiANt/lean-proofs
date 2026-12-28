module

public import FixedProof.Corner.CalcGb

@[expose] public section

/-! Change of the logarithmic derivative of the layer weight when one label is added (`m → m + 1`, `z → z + 1/r`) and when
`D` is raised. -/
open Finset
namespace Corner

/-- first order change of `psi` and of `Sk 2`, all arguments `≥ x₀ ≥ 1` -/
theorem psi_lin {x₀ x s : ℝ} (h1 : 1 ≤ x₀) (hx : x₀ ≤ x) (hs : x₀ ≤ x + s) :
    |psi (x + s) - psi x - s / x| ≤ |s| * (|s| + 1) * (1 / x₀) ^ 2 ∧ |Sk 2 (x + s) - Sk 2 x| ≤ 3 * |s| * (1 / x₀) ^ 2 := by
  have x0 : 0 < x₀ := by linarith
  have ge : ∀ u ∈ Set.uIcc x (x + s), x₀ ≤ u := fun u hu => (le_min hx hs).trans hu.1
  have inv : ∀ u, x₀ ≤ u → 1 / u ≤ 1 / x₀ := fun u hu => one_div_le_one_div_of_le x0 hu
  have i0 : 0 < 1 / x₀ := by positivity
  have i1 : 1 / x₀ ≤ 1 := (div_le_one x0).2 h1
  constructor
  · have hd : ∀ u ∈ Set.uIcc x (x + s), HasDerivWithinAt (fun u => psi u - u / x) (Sk 2 u - 1 / x) (Set.uIcc x (x + s)) u := fun u hu =>
      ((hasDerivAt_psi (x0.trans_le (ge u hu))).fun_sub ((hasDerivAt_id u).div_const x)).hasDerivWithinAt
    have := (convex_uIcc x (x + s)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := (|s| + 1) * (1 / x₀) ^ 2) hd (fun u hu => ?_)
      Set.left_mem_uIcc Set.right_mem_uIcc
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at this
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
      congr 1; ring
    · have u0 := x0.trans_le (ge u hu)
      have x1 : 0 < x := by linarith
      have hus : |u - x| ≤ |s| := by
        have := Set.abs_sub_left_of_mem_uIcc hu; rwa [add_sub_cancel_left] at this
      obtain ⟨b1, b2⟩ := S2_bounds u0
      have e : 1 / u - 1 / x = -((u - x) * (1 / u * (1 / x))) := by field_simp; ring
      have e2 : |1 / u - 1 / x| ≤ |s| * (1 / x₀) ^ 2 := by
        rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / u * (1 / x)), sq]
        exact mul_le_mul hus (mul_le_mul (inv u (ge u hu)) (inv x hx) (by positivity) i0.le) (by positivity) (abs_nonneg _)
      have e3 : 1 / u ^ 2 ≤ (1 / x₀) ^ 2 := by rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) (inv u (ge u hu)) 2
      have e4 := abs_le.1 e2
      rw [Real.norm_eq_abs, abs_le]
      have : 0 < (1 / x₀) ^ 2 := by positivity
      constructor <;> linarith [e4.1, e4.2]
  · have hd : ∀ u ∈ Set.uIcc x (x + s), HasDerivWithinAt (Sk 2) (-((2:ℕ) * Sk 3 u)) (Set.uIcc x (x + s)) u := fun u hu =>
      (hasDerivAt_Sk le_rfl (x0.trans_le (ge u hu))).hasDerivWithinAt
    have := (convex_uIcc x (x + s)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 3 * (1 / x₀) ^ 2) hd (fun u hu => ?_)
      Set.left_mem_uIcc Set.right_mem_uIcc
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at this
      exact this.trans (le_of_eq (by ring))
    · have u0 := x0.trans_le (ge u hu)
      obtain ⟨b1, b2⟩ := S3_bounds u0
      have b0 := Sk_nonneg 3 u0
      have u1 := inv u (ge u hu)
      have p0 : 0 < 1 / u := by positivity
      have p2 : (1 / u) ^ 2 ≤ (1 / x₀) ^ 2 := pow_le_pow_left₀ p0.le u1 2
      have e1 : 1 / 2 / u ^ 2 = 1 / 2 * (1 / u) ^ 2 := by rw [one_div_pow]; ring
      have e2 : 1 / u ^ 3 = (1 / u) ^ 2 * (1 / u) := by rw [← one_div_pow]; ring
      have e3 : (1 / u) ^ 2 * (1 / u) ≤ (1 / u) ^ 2 := mul_le_of_le_one_right (by positivity) (u1.trans i1)
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg b0, show |((2:ℕ):ℝ)| = 2 by norm_num]
      rw [e1, e2] at b2; linarith

/-- the sizes of the four arguments -/
theorem args {q g M y w : ℝ} (q0 : 0 < q) (q3 : q ≤ 1 / 3) (hg : g ≤ q / 100) (w1 : 1 ≤ w) (hM : w / 2 ≤ M) (hy : |y / M - q| ≤ g) :
    q / 3 * w ≤ y ∧ q / 3 * w ≤ M - y := by
  have M0 : 0 < M := by linarith
  have h := abs_le.1 hy
  have e : y = y / M * M := by field_simp
  have h1 : 99 / 100 * q ≤ y / M := by linarith
  have h2 : y / M ≤ 101 / 100 * q := by linarith
  have h3 : 99 / 100 * q * (w / 2) ≤ y / M * M := mul_le_mul h1 hM (by positivity) (by linarith)
  have h4 : (1 - 101 / 100 * q) * (w / 2) ≤ (1 - y / M) * M := mul_le_mul (by linarith) hM (by positivity) (by linarith)
  constructor
  · rw [e]; nlinarith
  · have : M - y = (1 - y / M) * M := by field_simp
    rw [this]; nlinarith

/-- `(1 - q) / (M - y + 1) - q / (y + 1)` near `(y / M - q) / (M v)`, and the sum of the reciprocals -/
theorem pair_lin {q : ℝ} (q0 : 0 < q) (q3 : q ≤ 1 / 3) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (g M y w : ℝ), g ≤ q / 100 → 1 ≤ w → w / 2 ≤ M → |y / M - q| ≤ g →
    |(1 - q) / (M - y + 1) - q / (y + 1) - (y / M - q) * (1 / M) / (q * (1 - q))| ≤ C * (g ^ 2 * (1 / w) + (1 / w) ^ 2) ∧
    |1 / (M - y + 1) + 1 / (y + 1) - 1 / M / (q * (1 - q))| ≤ C * (g * (1 / w) + (1 / w) ^ 2) := by
  have q1 : 0 < 1 - q := by linarith
  refine ⟨1 + 100 * (1 / q) ^ 4, by linarith [show 0 < 100 * (1 / q) ^ 4 by positivity], fun g M y w hg w1 hM hy => ?_⟩
  obtain ⟨a1, a2⟩ := args q0 q3 hg w1 hM hy
  have w0 : 0 < w := by linarith
  have M0 : 0 < M := by linarith
  have qw : 0 < q / 3 * w := by positivity
  have y0 : 0 < y := by linarith
  have z0 : 0 < M - y := by linarith
  have g0 : 0 ≤ g := (abs_nonneg _).trans hy
  have hb : ∀ x, q / 3 * w ≤ x → 1 / x ≤ 3 * (1 / q) * (1 / w) := fun x hx =>
    (one_div_le_one_div_of_le qw hx).trans (le_of_eq (by field_simp))
  have hc : ∀ x, q / 3 * w ≤ x → |1 / (x + 1) - 1 / x| ≤ 9 * (1 / q) ^ 2 * (1 / w) ^ 2 := fun x hx => by
    have x0 : 0 < x := by linarith
    have e : 1 / (x + 1) - 1 / x = -(1 / (x + 1) * (1 / x)) := by field_simp; ring
    rw [e, abs_neg, abs_of_pos (by positivity)]
    calc _ ≤ 3 * (1 / q) * (1 / w) * (3 * (1 / q) * (1 / w)) := mul_le_mul (hb _ (by linarith)) (hb _ hx) (by positivity) (by positivity)
      _ = _ := by ring
  have c1 := hc y a1; have c2 := hc (M - y) a2
  have b1 := hb y a1; have b2 := hb (M - y) a2
  have iM : 1 / M ≤ 2 * (1 / w) := by
    calc 1 / M ≤ 1 / (w / 2) := one_div_le_one_div_of_le (by positivity) hM
      _ = _ := by field_simp
  set a := y / M with ha
  have ey : y = a * M := by rw [ha]; field_simp
  have hq1 : 1 ≤ 1 / q := by rw [le_div_iff₀ q0]; linarith
  have iq1 : 1 / (1 - q) ≤ 2 := by rw [div_le_iff₀ q1]; linarith
  have z1 : 1 / y ≤ 3 * (1 / q) * (1 / w) := b1
  -- everything over `M (1 - a)`, `M a`
  have ha0 : 0 < a := by have := (abs_le.1 hy).1; linarith
  have ha1 : 1 / 2 ≤ 1 - a := by have := (abs_le.1 hy).2; linarith
  have ha2 : 0 < 1 - a := by linarith
  have ia : 1 / a ≤ 2 * (1 / q) := by
    rw [mul_one_div, div_le_div_iff₀ ha0 q0]; have := (abs_le.1 hy).1; linarith
  have ia1 : 1 / (1 - a) ≤ 2 := by rw [div_le_iff₀ ha2]; linarith
  have eMy : M - y = (1 - a) * M := by rw [ey]; ring
  set F := 1 / M * (1 / a * (1 / (1 - a))) * (1 / q * (1 / (1 - q))) with hF
  have F0 : 0 < F := by positivity
  have F1 : F ≤ 16 * (1 / q) ^ 2 * (1 / w) := by
    calc F ≤ 2 * (1 / w) * (2 * (1 / q) * 2) * (1 / q * 2) := by rw [hF]; gcongr
      _ = _ := by ring
  have k1 : |q + a - 1| ≤ 1 := by
    have := abs_le.1 hy; rw [abs_le]; constructor <;> linarith
  have E1 : 1 / (M - y) + 1 / y - 1 / M / (q * (1 - q)) = (a - q) * (q + a - 1) * F := by
    rw [eMy, ey, hF]; field_simp; ring
  have E2 : (1 - q) / (M - y) - q / y - (a - q) * (1 / M) / (q * (1 - q)) = (a - q) * ((a - q) * (q + a - 1)) * F := by
    rw [eMy, ey, hF]; field_simp; ring
  have w2 : 0 < (1 / w) ^ 2 := by positivity
  have q2 : (1 / q) ^ 2 ≤ (1 / q) ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
  have B1 : |(a - q) * (q + a - 1) * F| ≤ 16 * (1 / q) ^ 2 * (g * (1 / w)) := by
    rw [abs_mul, abs_mul, abs_of_pos F0]
    calc _ ≤ g * 1 * (16 * (1 / q) ^ 2 * (1 / w)) := by gcongr
      _ = _ := by ring
  have B2 : |(a - q) * ((a - q) * (q + a - 1)) * F| ≤ 16 * (1 / q) ^ 2 * (g ^ 2 * (1 / w)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos F0]
    calc _ ≤ g * (g * 1) * (16 * (1 / q) ^ 2 * (1 / w)) := by gcongr
      _ = _ := by ring
  have fin : ∀ X : ℝ, 0 ≤ X → 16 * (1 / q) ^ 2 * X + 18 * (1 / q) ^ 2 * (1 / w) ^ 2 ≤ (1 + 100 * (1 / q) ^ 4) * (X + (1 / w) ^ 2) := fun X hX => by
    have h1 := mul_le_mul_of_nonneg_right q2 hX
    have h2 := mul_le_mul_of_nonneg_right q2 w2.le
    have h3 : 0 ≤ (1 / q) ^ 4 * X := by positivity
    have h4 : 0 ≤ (1 / q) ^ 4 * (1 / w) ^ 2 := by positivity
    linarith
  have c1 := abs_le.1 c1; have c2 := abs_le.1 c2
  constructor
  · refine le_trans ?_ (fin _ (by positivity))
    have e : (1 - q) / (M - y + 1) - q / (y + 1) - (a - q) * (1 / M) / (q * (1 - q))
        = (a - q) * ((a - q) * (q + a - 1)) * F + ((1 - q) * (1 / (M - y + 1) - 1 / (M - y)) - q * (1 / (y + 1) - 1 / y)) := by
      rw [← E2]; ring
    rw [e]; refine (abs_add_le _ _).trans (add_le_add B2 ?_)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos q0, abs_of_pos q1]
    have x1 := mul_le_mul_of_nonneg_left (abs_le.2 c1) q0.le
    have x2 := mul_le_mul_of_nonneg_left (abs_le.2 c2) q1.le
    have x3 : 0 < (1 / q) ^ 2 * (1 / w) ^ 2 := by positivity
    linarith
  · refine le_trans ?_ (fin _ (by positivity))
    have e : 1 / (M - y + 1) + 1 / (y + 1) - 1 / M / (q * (1 - q))
        = (a - q) * (q + a - 1) * F + ((1 / (M - y + 1) - 1 / (M - y)) + (1 / (y + 1) - 1 / y)) := by
      rw [← E1]; ring
    rw [e]; refine (abs_add_le _ _).trans (add_le_add B1 ?_)
    rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]

/-- one label more, `D` fixed. `M, N` are the two sizes at the smaller width. -/
theorem shift_m {q : ℝ} (q0 : 0 < q) (q3 : q ≤ 1 / 3) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (g D y w : ℝ) (M N : ℕ), g ≤ q / 100 → 6 ≤ q * w → w / 2 ≤ M →
    w / 2 ≤ (N + 1 : ℕ) → |y / M - q| ≤ g → |(D - y) / (N + 1 : ℕ) - q| ≤ g →
    |f0 (M + 1) N D (y + q) - f0 M (N + 1) D y - ((y / M - q) * (1 / M) + ((D - y) / (N + 1 : ℕ) - q) * (1 / (N + 1 : ℕ))) / (q * (1 - q))|
      ≤ C * (g ^ 2 * (1 / w) + (1 / w) ^ 2) ∧
    |f1 (M + 1) N D (y + q) - f1 M (N + 1) D y| ≤ C * (1 / w) ^ 2 := by
  obtain ⟨C, hC, H⟩ := pair_lin q0 q3
  have q1 : 0 < 1 - q := by linarith
  have qi : 0 < (3 * (1 / q)) ^ 2 := by positivity
  refine ⟨2 * C + 12 * (3 * (1 / q)) ^ 2, by linarith, fun g D y w M N hg w1 hM hN h1 h2 => ?_⟩
  have w0 : 1 ≤ w := by nlinarith
  obtain ⟨a1, a2⟩ := args q0 q3 hg w0 hM h1
  obtain ⟨b1, b2⟩ := args q0 q3 hg w0 hN h2
  have p1 := (H g M y w hg w0 hM h1).1
  have p2 := (H g _ (D - y) w hg w0 hN h2).1
  set x₀ := q / 3 * w with hx
  have hx1 : 1 ≤ x₀ := by rw [hx]; linarith
  push_cast at b1 b2 p2 ⊢
  have ex : 1 / x₀ = 3 * (1 / q) * (1 / w) := by rw [hx]; field_simp
  have bnd : ∀ s : ℝ, |s| ≤ 1 → |s| * (|s| + 1) * (1 / x₀) ^ 2 ≤ 2 * ((3 * (1 / q)) ^ 2 * (1 / w) ^ 2) ∧ 3 * |s| * (1 / x₀) ^ 2 ≤ 3 * ((3 * (1 / q)) ^ 2 * (1 / w) ^ 2) := fun s hs => by
    rw [ex, mul_pow]
    have s0 := abs_nonneg s
    have : |s| * (|s| + 1) ≤ 2 := by nlinarith
    constructor
    · gcongr
    · gcongr; linarith
  have q1' : |1 - q| ≤ 1 := by rw [abs_of_pos q1]; linarith
  have q2' : |q| ≤ 1 := by rw [abs_of_pos q0]; linarith
  have q3' : |-q| ≤ 1 := by rw [abs_neg]; exact q2'
  have q4' : |-(1 - q)| ≤ 1 := by rw [abs_neg]; exact q1'
  obtain ⟨u1, v1⟩ := psi_lin hx1 (by linarith : x₀ ≤ M - y + 1) (by linarith : x₀ ≤ M - y + 1 + (1 - q))
  obtain ⟨u2, v2⟩ := psi_lin hx1 (by linarith : x₀ ≤ y + 1) (by linarith : x₀ ≤ y + 1 + q)
  obtain ⟨u3, v3⟩ := psi_lin hx1 (by linarith : x₀ ≤ D - y + 1) (by linarith : x₀ ≤ D - y + 1 + -q)
  obtain ⟨u4, v4⟩ := psi_lin hx1 (by linarith : x₀ ≤ N + 1 - D + y + 1) (by linarith : x₀ ≤ N + 1 - D + y + 1 + -(1 - q))
  have u1 := abs_le.1 (u1.trans (bnd _ q1').1); have u2 := abs_le.1 (u2.trans (bnd _ q2').1)
  have u3 := abs_le.1 (u3.trans (bnd _ q3').1); have u4 := abs_le.1 (u4.trans (bnd _ q4').1)
  have v1 := abs_le.1 (v1.trans (bnd _ q1').2); have v2 := abs_le.1 (v2.trans (bnd _ q2').2)
  have v3 := abs_le.1 (v3.trans (bnd _ q3').2); have v4 := abs_le.1 (v4.trans (bnd _ q4').2)
  have e1 : (M:ℝ) + 1 - (y + q) + 1 = M - y + 1 + (1 - q) := by ring
  have e2 : y + q + 1 = y + 1 + q := by ring
  have e3 : D - (y + q) + 1 = D - y + 1 + -q := by ring
  have e4 : (N:ℝ) - D + (y + q) + 1 = N + 1 - D + y + 1 + -(1 - q) := by ring
  have p1 := abs_le.1 p1; have p2 := abs_le.1 p2
  have e5 : (N:ℝ) + 1 - (D - y) + 1 = N + 1 - D + y + 1 := by ring
  rw [e5] at p2
  set Y := (3 * (1 / q)) ^ 2 * (1 / w) ^ 2 with hY
  have Y0 : 0 < Y := by positivity
  set Z := C * (g ^ 2 * (1 / w) + (1 / w) ^ 2) with hZ
  have Z0 : 0 ≤ (3 * (1 / q)) ^ 2 * (g ^ 2 * (1 / w)) := by positivity
  have T1 : (2 * C + 12 * (3 * (1 / q)) ^ 2) * (g ^ 2 * (1 / w) + (1 / w) ^ 2) = 2 * Z + 12 * Y + 12 * ((3 * (1 / q)) ^ 2 * (g ^ 2 * (1 / w))) := by
    rw [hY, hZ]; ring
  have T2 : (2 * C + 12 * (3 * (1 / q)) ^ 2) * (1 / w) ^ 2 = 2 * C * (1 / w) ^ 2 + 12 * Y := by rw [hY]; ring
  have T3 : 0 ≤ 2 * C * (1 / w) ^ 2 := by positivity
  constructor
  · rw [T1, f0, f0]
    push_cast
    rw [e1, e2, e3, e4]
    have k1 : (1 - q) / (N + 1 - D + y + 1) = -(-(1 - q) / (N + 1 - D + y + 1)) := by ring
    have k2 : q / (D - y + 1) = -(-q / (D - y + 1)) := by ring
    rw [k1, k2] at p2
    have k3 : (y / M - q) * (1 / M) / (q * (1 - q)) + ((D - y) / ((N:ℝ) + 1) - q) * (1 / ((N:ℝ) + 1)) / (q * (1 - q))
      = ((y / M - q) * (1 / M) + ((D - y) / ((N:ℝ) + 1) - q) * (1 / ((N:ℝ) + 1))) / (q * (1 - q)) := by ring
    rw [← k3, abs_le]
    constructor <;> linarith only [u1.1, u1.2, u2.1, u2.2, u3.1, u3.2, u4.1, u4.2, p1.1, p1.2, p2.1, p2.2, Y0, Z0]
  · rw [T2, f1, f1]
    push_cast
    rw [e1, e2, e3, e4, abs_le]
    constructor <;> linarith only [v1.1, v1.2, v2.1, v2.2, v3.1, v3.2, v4.1, v4.2, T3]

/-- `D` raised by `Δ` -/
theorem shift_D {q : ℝ} (q0 : 0 < q) (q3 : q ≤ 1 / 3) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (g D Δ y w : ℝ) (M N : ℕ), g ≤ q / 100 → 6 ≤ q * w →
    w / 2 ≤ N → 0 ≤ Δ → |(D - y) / N - q| ≤ g → |(D + Δ - y) / N - q| ≤ g →
    |f0 M N (D + Δ) y - f0 M N D y - Δ * (1 / N) / (q * (1 - q))| ≤ C * (Δ * (1 / w)) * (g + (Δ + 1) * (1 / w)) ∧
    |f1 M N (D + Δ) y - f1 M N D y| ≤ C * (Δ * (1 / w)) * (1 / w) := by
  obtain ⟨C, hC, H⟩ := pair_lin q0 q3
  have q1 : 0 < 1 - q := by linarith
  have qi : 0 < (3 * (1 / q)) ^ 2 := by positivity
  refine ⟨2 * C + 12 * (3 * (1 / q)) ^ 2, by linarith, fun g D Δ y w M N hg w1 hN hΔ h1 h2 => ?_⟩
  have w0 : 1 ≤ w := by nlinarith
  have iw : 0 < 1 / w := by positivity
  have g0 : 0 ≤ g := (abs_nonneg _).trans h1
  obtain ⟨a1, a2⟩ := args q0 q3 hg w0 hN h1
  obtain ⟨b1, b2⟩ := args q0 q3 hg w0 hN h2
  have p1 := (H g N (D - y) w hg w0 hN h1).2
  set x₀ := q / 3 * w with hx
  have hx1 : 1 ≤ x₀ := by rw [hx]; linarith
  have ex : 1 / x₀ = 3 * (1 / q) * (1 / w) := by rw [hx]; field_simp
  obtain ⟨u1, v1⟩ := psi_lin hx1 (by linarith : x₀ ≤ D - y + 1) (by linarith : x₀ ≤ D - y + 1 + Δ)
  obtain ⟨u2, v2⟩ := psi_lin hx1 (by linarith : x₀ ≤ N - D + y + 1) (by linarith : x₀ ≤ N - D + y + 1 + -Δ)
  rw [ex, mul_pow] at u1 v1 u2 v2
  rw [abs_neg] at u2 v2
  rw [abs_of_nonneg hΔ] at u1 v1 u2 v2
  have u1 := abs_le.1 u1; have u2 := abs_le.1 u2; have v1 := abs_le.1 v1; have v2 := abs_le.1 v2
  have e5 : (N:ℝ) - (D - y) + 1 = N - D + y + 1 := by ring
  rw [e5] at p1
  have p1 : |Δ * (1 / (N - D + y + 1) + 1 / (D - y + 1) - 1 / N / (q * (1 - q)))| ≤ Δ * (C * (g * (1 / w) + (1 / w) ^ 2)) := by
    rw [abs_mul, abs_of_nonneg hΔ]; gcongr
  have p1 := abs_le.1 p1
  have e1 : D + Δ - y + 1 = D - y + 1 + Δ := by ring
  have e2 : (N:ℝ) - (D + Δ) + y + 1 = N - D + y + 1 + -Δ := by ring
  constructor
  · rw [f0, f0, e1, e2]
    have T : (2 * C + 12 * (3 * (1 / q)) ^ 2) * (Δ * (1 / w)) * (g + (Δ + 1) * (1 / w))
        = Δ * (C * (g * (1 / w) + (1 / w) ^ 2)) + 2 * (Δ * (Δ + 1) * ((3 * (1 / q)) ^ 2 * (1 / w) ^ 2))
          + (C * Δ * (1 / w) * g + 12 * (3 * (1 / q)) ^ 2 * (Δ * (1 / w)) * g + C * Δ * (1 / w) ^ 2 + 2 * C * Δ ^ 2 * (1 / w) ^ 2
            + 10 * (Δ * (Δ + 1) * ((3 * (1 / q)) ^ 2 * (1 / w) ^ 2))) := by ring
    have T0 : 0 ≤ C * Δ * (1 / w) * g + 12 * (3 * (1 / q)) ^ 2 * (Δ * (1 / w)) * g + C * Δ * (1 / w) ^ 2 + 2 * C * Δ ^ 2 * (1 / w) ^ 2
            + 10 * (Δ * (Δ + 1) * ((3 * (1 / q)) ^ 2 * (1 / w) ^ 2)) := by positivity
    have k1 : Δ * (1 / (N - D + y + 1) + 1 / (D - y + 1) - 1 / N / (q * (1 - q)))
      = -(-Δ / (N - D + y + 1)) + Δ / (D - y + 1) - Δ * (1 / N) / (q * (1 - q)) := by ring
    rw [k1] at p1
    rw [T, abs_le]
    constructor <;> linarith only [u1.1, u1.2, u2.1, u2.2, p1.1, p1.2, T0]
  · rw [f1, f1, e1, e2]
    have T : (2 * C + 12 * (3 * (1 / q)) ^ 2) * (Δ * (1 / w)) * (1 / w) = 2 * (3 * Δ * ((3 * (1 / q)) ^ 2 * (1 / w) ^ 2))
      + (2 * C * Δ * (1 / w) ^ 2 + 6 * (Δ * ((3 * (1 / q)) ^ 2 * (1 / w) ^ 2))) := by ring
    have T0 : 0 ≤ 2 * C * Δ * (1 / w) ^ 2 + 6 * (Δ * ((3 * (1 / q)) ^ 2 * (1 / w) ^ 2)) := by positivity
    rw [T, abs_le]
    constructor <;> linarith only [v1.1, v1.2, v2.1, v2.2, T0]
end Corner
