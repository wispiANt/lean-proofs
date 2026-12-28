module

public import FixedProof.Corner.CalcBase
public import FixedProof.Corner.CalcCmp

@[expose] public section

/-! The layer weight `P.W m D` is an admissible weight (`Sys`) around `x_m`, with the values of the derivatives at
the ranks that occur. -/
open Finset
namespace Corner

structure WF {r : ℕ} (K : ℝ) (P : Dat r) (m : ℕ) (D : ℝ) : Prop where
  S : Sys K P.h P.w P.t (P.x m - 3 * P.t) (P.x m + P.t / (16 * r)) (P.W m D) (f0 m (P.n - m : ℕ) D) (f1 m (P.n - m : ℕ) D)
    (f2 m (P.n - m : ℕ) D) (f3 m (P.n - m : ℕ) D)
  small : 4 * K * P.h ≤ 1
  er1 : er P.h P.w ≤ K * P.et
  er2 : K * P.et ≤ 1
  tw : (P.t : ℝ) ≤ P.w
  e0 : 0 < P.et
  iw : 1 / P.w ≤ P.et * P.h ^ 2
  eb : 100 ≤ P.et * P.t
  tlo : r * P.h * P.w / 2 ≤ P.t
  thi : (P.t : ℝ) ≤ 2 * r * P.h * P.w
  h2 : P.h ≤ P.et ^ 2
  kr : 100 * r ≤ K
  wide : ∀ y ∈ Set.Ioo (P.x m - 3 * P.t) (P.x m + P.t / (16 * r)), Pp m (P.n - m : ℕ) D y ∧ |y / m - 1 / r| ≤ K * P.h ∧
    |(D - y) / ((P.n - m : ℕ) : ℝ) - 1 / r| ≤ K * P.h
  mn : m < P.n
  cN : ((P.n - m : ℕ) : ℝ) = P.n - m
  m2 : P.w / 2 ≤ m
  m3 : (m:ℝ) ≤ 2 * P.w
  N2 : P.w / 2 ≤ ((P.n - m : ℕ) : ℝ)
  mN : (m:ℝ) ≤ 3 / 2 * ((P.n - m : ℕ) : ℝ)
  mem : ∀ z, |z - P.x m| ≤ 6 * P.et * P.t → z ∈ Set.Ioo (P.x m - 3 * P.t + P.t + 1) (P.x m + P.t / (16 * r))
  va : ∀ z, |z - P.x m| ≤ 6 * P.et * P.t → |z / m - (1 / r - P.h)| ≤ K * (P.et * P.h) ∧
    |(D - z) / ((P.n - m : ℕ) : ℝ) - (1 / r + P.h)| ≤ K * (P.et * P.h)
  v0 : ∀ z, |z - P.x m| ≤ 6 * P.et * P.t →
    |f0 m (P.n - m : ℕ) D z - 2 * P.h / (1 / r * (1 - 1 / r))| ≤ K * (P.et * P.h)
  v1 : ∀ z, |z - P.x m| ≤ 6 * P.et * P.t →
    |f1 m (P.n - m : ℕ) D z + (1 / m + 1 / ((P.n - m : ℕ) : ℝ)) / (1 / r * (1 - 1 / r))| ≤ K * (P.et * (1 / P.w))
  v2 : ∀ z, |z - P.x m| ≤ 6 * P.et * P.t →
    |f2 m (P.n - m : ℕ) D z - (1 - 2 * (1 / r)) * ((1 / (m:ℝ)) ^ 2 - (1 / ((P.n - m : ℕ) : ℝ)) ^ 2) / (1 / r * (1 - 1 / r)) ^ 2|
      ≤ K * (P.et * (1 / P.w ^ 2))

set_option maxHeartbeats 4000000 in
theorem win_ev (r : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ → Ev r fun P => P.et ≤ δ ∧ ∀ m D, W3 P m D → WF K P m D := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, le_rfl, fun δ hδ => ⟨1, one_pos, fun P _ => absurd P.r3 hr⟩⟩
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  obtain ⟨C, hC, HB⟩ := base_ev r
  obtain ⟨K1, δ₁, hK1, hδ₁, H1⟩ := props hC hr
  have cc : (0:ℝ) < 1 / (2 * r) := by positivity
  obtain ⟨K2, hK2, H2⟩ := f_near cc
  have hC0 : 0 < C := by linarith
  have hK10 : 0 < K1 := by linarith
  have hK20 : 0 < K2 := by linarith
  set q : ℝ := 1 / r with hq
  have q0 : 0 < q := by positivity
  have q3 : q ≤ 1 / 3 := by rw [hq]; exact one_div_le_one_div_of_le (by norm_num) hr3
  have q1 : 0 < 1 - q := by linarith
  set v := q * (1 - q) with hv
  have v0 : 0 < v := by positivity
  have v4 : v ≤ 1 / 4 := by rw [hv]; nlinarith [sq_nonneg (q - 1 / 2)]
  have iv4 : 4 ≤ 1 / v := by rw [le_div_iff₀ v0]; linarith
  set L := 2 + K1 + 12 * r with hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨K, k1, k2, k3, k4, k5, k6⟩ : ∃ K : ℝ, 1 ≤ K ∧ (2 * K2 * L ^ 2 + 2 * L * (1 / v)) ≤ K ∧ 4 * (1 / v) + K2 * L ≤ K ∧
      2 * K1 + 24 * r + 2 * K1 * (1 / v) + 2 * K2 * L ^ 2 + 48 * r * (1 / v) ≤ K ∧
      8 * (1 / v) ^ 2 + K2 * L + K2 ≤ K ∧ C + 100 * r + L ≤ K := by
    refine ⟨1 + (2 * K2 * L ^ 2 + 2 * L * (1 / v)) + (4 * (1 / v) + K2 * L) + (2 * K1 + 24 * r + 2 * K1 * (1 / v) + 2 * K2 * L ^ 2 + 48 * r * (1 / v))
      + (8 * (1 / v) ^ 2 + K2 * L + K2) + (C + 100 * r + L), ?_⟩
    have a1 : 0 < 2 * K2 * L ^ 2 + 2 * L * (1 / v) := by positivity
    have a2 : 0 < 4 * (1 / v) + K2 * L := by positivity
    have a3 : 0 < 2 * K1 + 24 * r + 2 * K1 * (1 / v) + 2 * K2 * L ^ 2 + 48 * r * (1 / v) := by positivity
    have a4 : 0 < 8 * (1 / v) ^ 2 + K2 * L + K2 := by positivity
    have a5 : 0 < C + 100 * r + L := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have K0 : 0 < K := by linarith
  refine ⟨K, k1, fun δ hδ => ?_⟩
  obtain ⟨d, d0, dδ, d1, d2, d3, d4, d5, d6, d7⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ d ≤ δ₁ ∧ C * d ≤ 1 / 2 ∧ d ≤ 1 / (100 * r) ∧
      200 * C * K * d ≤ 1 ∧ 8 * K * d ≤ 1 ∧ K2 * L * d ≤ 1 / 2 ∧ 10 * (K1 + K2 * L ^ 2) * d ≤ 1 := by
    have h : ∀ a : ℝ, 0 < a → ∃ d : ℝ, 0 < d ∧ ∀ e ≤ d, a * e ≤ 1 / 2 := fun a ha => ⟨1 / (2 * a), by positivity, fun e he => by
      calc a * e ≤ a * (1 / (2 * a)) := by gcongr
        _ = 1 / 2 := by field_simp⟩
    obtain ⟨e1, p1, h1⟩ := h C hC0
    obtain ⟨e2, p2, h2⟩ := h (200 * C * K) (by positivity)
    obtain ⟨e3, p3, h3⟩ := h (8 * K) (by positivity)
    obtain ⟨e4, p4, h4⟩ := h (K2 * L) (by positivity)
    obtain ⟨e5, p5, h5⟩ := h (10 * (K1 + K2 * L ^ 2)) (by positivity)
    have p6 : (0:ℝ) < 1 / (100 * r) := by positivity
    refine ⟨min δ (min δ₁ (min (1 / (100 * r)) (min e1 (min e2 (min e3 (min e4 e5)))))), by
      simp only [lt_min_iff]; exact ⟨hδ, hδ₁, p6, p1, p2, p3, p4, p5⟩, ?_⟩
    set d := min δ (min δ₁ (min (1 / (100 * r)) (min e1 (min e2 (min e3 (min e4 e5)))))) with hd
    have := le_refl d
    nth_rewrite 2 [hd] at this
    simp only [le_min_iff] at this
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := this
    exact ⟨g1, g2, h1 _ g4, g3, by linarith [h2 _ g5], by linarith [h3 _ g6], h4 _ g7, by linarith [h5 _ g8]⟩
  have d100 : d ≤ 1 / 300 := d3.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  refine (HB d d0).imp fun P B => ⟨B.ed.trans dδ, fun m D W => ?_⟩
  obtain ⟨mn, mlo, mhi, Nlo, cN, pr⟩ := H1 d d1 P B m D W
  have h0 := B.h0; have e0 := B.t0; have w0 := B.w0; have he := B.h_e; have hd := B.h_d; have ed := B.ed
  have s0 := B.s0
  have T3 := B.T3
  have t0 : (0:ℝ) < P.t := by linarith
  have thi := B.t_hi d2; have tlo := B.t_lo d2
  have m2 : P.w / 2 ≤ m := by have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - 4 * P.et) w0.le; linarith
  have N2 : P.w / 2 ≤ ((P.n - m : ℕ) : ℝ) := by have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - 4 * P.et) w0.le; linarith
  have m0 : (0:ℝ) < m := by linarith
  have N0 : (0:ℝ) < ((P.n - m : ℕ) : ℝ) := by linarith
  have et1 : P.et ≤ 1 := by linarith
  have sge : P.sg ≤ P.et := B.se.trans B.ee
  have sg2 : P.sg ≤ P.et ^ 2 := B.s_ee
  have hsg := B.hs
  have ebig := B.et_big (by linarith)
  have ebig2 : 100 * r ≤ P.et * P.t := by
    refine le_trans ?_ ebig
    rw [le_div_iff₀ d0]
    calc 100 * r * d ≤ 100 * r * (1 / (100 * r)) := by gcongr
      _ = 1 := by field_simp
  have iw : 1 / P.w ≤ P.et * P.h ^ 2 := by
    refine B.iw.trans ?_
    gcongr
    calc C * P.sg ^ 2 = (C * P.sg) * P.sg := by ring
      _ ≤ 1 * P.et := by gcongr; have := mul_le_mul_of_nonneg_left (sge.trans ed) hC0.le; linarith
      _ = _ := one_mul _
  have iw2 : 1 / P.w ≤ P.et * P.h := iw.trans (by gcongr; exact pow_le_of_le_one h0.le (by linarith) two_ne_zero)
  have iw3 : 1 / P.w ≤ P.h := iw2.trans (mul_le_of_le_one_left h0.le et1)
  have h2e : P.h ^ 2 ≤ P.et * P.h := by rw [sq]; exact mul_le_mul_of_nonneg_right he h0.le
  have i2 : ∀ X : ℝ, P.w / 2 ≤ X → 1 / X ≤ 2 * (1 / P.w) := fun X hX => by
    calc 1 / X ≤ 1 / (P.w / 2) := one_div_le_one_div_of_le (by positivity) hX
      _ = _ := by field_simp
  have im := i2 _ m2; have iN := i2 _ N2
  have im0 : 0 < 1 / (m:ℝ) := by positivity
  have iN0 : 0 < 1 / ((P.n - m : ℕ) : ℝ) := by positivity
  set N : ℕ := P.n - m with hN
  have tw2 : P.t * (1 / P.w) ≤ 2 * r * P.h := by rw [mul_one_div, div_le_iff₀ w0]; linarith
  -- `s / m` for `|s| ≤ T`
  have sm : ∀ (s T X : ℝ), |s| ≤ T → P.w / 2 ≤ X → |s / X| ≤ 2 * T * (1 / P.w) := fun s T X hs hX => by
    have X0 : 0 < X := by linarith
    have T0 := (abs_nonneg _).trans hs
    rw [abs_div, abs_of_pos X0, div_eq_mul_one_div]
    calc |s| * (1 / X) ≤ T * (2 * (1 / P.w)) := by gcongr; exact i2 X hX
      _ = _ := by ring
  have prop1 : ∀ y, |y - P.x m| ≤ 3 * P.t → |y / m - q| ≤ L * P.h ∧ |(D - y) / N - q| ≤ L * P.h := fun y hy => by
    obtain ⟨a, b⟩ := pr (y - P.x m)
    rw [add_sub_cancel] at a b
    have c1 := sm _ _ _ hy m2; have c2 := sm _ _ _ hy N2
    have c3 : 2 * (3 * P.t) * (1 / P.w) ≤ 12 * r * P.h := by
      calc _ = 6 * (P.t * (1 / P.w)) := by ring
        _ ≤ 6 * (2 * r * P.h) := by gcongr
        _ = _ := by ring
    have c4 : K1 * (P.et * P.h) ≤ K1 * P.h := by gcongr; exact mul_le_of_le_one_left h0.le et1
    constructor
    · have e : y / m - q = (y / m - (q - P.h) - (y - P.x m) / m) - P.h + (y - P.x m) / m := by ring
      rw [e]; refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      rw [abs_of_pos h0]
      calc _ ≤ K1 * P.h + P.h + 12 * r * P.h := add_le_add (add_le_add (a.trans c4) le_rfl) (c1.trans c3)
        _ ≤ _ := by rw [hL]; linarith
    · have e : (D - y) / N - q = ((D - y) / N - (q + P.h) + (y - P.x m) / N) + P.h - (y - P.x m) / N := by ring
      rw [e]; refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_of_pos h0]
      calc _ ≤ K1 * P.h + P.h + 12 * r * P.h := add_le_add (add_le_add (b.trans c4) le_rfl) (c2.trans c3)
        _ ≤ _ := by rw [hL]; linarith
  have cq : 1 / (2 * (r:ℝ)) = q / 2 := by rw [hq]; field_simp
  have c1 : 1 / (2 * (r:ℝ)) ≤ 1 / 2 := by rw [cq]; linarith
  have fn := fun (y : ℝ) (hy : |y - P.x m| ≤ 3 * P.t) => H2 m N D y P.w q (L * P.h) (by linarith [B.w3])
    (le_trans (mul_le_mul_of_nonneg_right c1 w0.le) (by linarith)) (le_trans (mul_le_mul_of_nonneg_right c1 w0.le) (by linarith)) (by rw [cq]; linarith) (by linarith) (prop1 y hy).1 (prop1 y hy).2
    (by calc K2 * (L * P.h) ≤ K2 * L * d := by rw [← mul_assoc]; gcongr
          _ ≤ 1 := by linarith) (iw3.trans (le_mul_of_one_le_left h0.le hL1))
  have e0b : K2 * ((L * P.h) ^ 2 + 1 / P.w) ≤ 2 * K2 * L ^ 2 * (P.et * P.h) := by
    have : 1 / P.w ≤ L ^ 2 * (P.et * P.h) := iw2.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL1))
    have : (L * P.h) ^ 2 ≤ L ^ 2 * (P.et * P.h) := by rw [mul_pow]; gcongr
    calc _ ≤ K2 * (L ^ 2 * (P.et * P.h) + L ^ 2 * (P.et * P.h)) := by gcongr
      _ = _ := by ring
  have I3 : ∀ y ∈ Set.Ioo (P.x m - 3 * P.t) (P.x m + P.t / (16 * r)), |y - P.x m| ≤ 3 * P.t := fun y hy => by
    have : (P.t:ℝ) / (16 * r) ≤ 3 * P.t := by rw [div_le_iff₀ (by positivity)]; have := mul_le_mul_of_nonneg_left hr3 t0.le; linarith
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have mem : ∀ z, |z - P.x m| ≤ 6 * P.et * P.t → z ∈ Set.Ioo (P.x m - 3 * P.t + P.t + 1) (P.x m + P.t / (16 * r)) := fun z hz => by
    have h := abs_le.1 hz
    have e1 : 6 * P.et * P.t < P.t / (16 * r) := by
      rw [lt_div_iff₀ (by positivity)]
      have : P.et * (100 * r) ≤ 1 := by
        calc P.et * (100 * r) ≤ 1 / (100 * r) * (100 * r) := by gcongr; exact ed.trans d3
          _ = 1 := by field_simp
      calc 6 * P.et * P.t * (16 * r) = 96 / 100 * (P.et * (100 * r)) * P.t := by ring
        _ ≤ 96 / 100 * 1 * P.t := by gcongr
        _ < _ := by linarith
    have e2 : 6 * P.et * P.t ≤ 6 * (1 / 300) * P.t := by gcongr; linarith
    constructor <;> linarith
  have I6 : ∀ z, |z - P.x m| ≤ 6 * P.et * P.t → |z - P.x m| ≤ 3 * P.t := fun z hz => hz.trans (by
    have : 6 * P.et * P.t ≤ 6 * (1 / 300) * P.t := by gcongr; linarith
    linarith)
  have s6 : 2 * (6 * P.et * P.t) * (1 / P.w) ≤ 24 * r * (P.et * P.h) := by
    calc _ = 12 * P.et * (P.t * (1 / P.w)) := by ring
      _ ≤ 12 * P.et * (2 * r * P.h) := by gcongr
      _ = _ := by ring
  have va : ∀ z, |z - P.x m| ≤ 6 * P.et * P.t → |z / m - (q - P.h)| ≤ (K1 + 24 * r) * (P.et * P.h) ∧
      |(D - z) / N - (q + P.h)| ≤ (K1 + 24 * r) * (P.et * P.h) := fun z hz => by
    obtain ⟨a, b⟩ := pr (z - P.x m)
    rw [add_sub_cancel] at a b
    have c1 := (sm _ _ _ hz m2).trans s6; have c2 := (sm _ _ _ hz N2).trans s6
    constructor
    · have e : z / m - (q - P.h) = (z / m - (q - P.h) - (z - P.x m) / m) + (z - P.x m) / m := by ring
      rw [e]; refine (abs_add_le _ _).trans ((add_le_add a c1).trans (le_of_eq (by ring)))
    · have e : (D - z) / N - (q + P.h) = ((D - z) / N - (q + P.h) + (z - P.x m) / N) - (z - P.x m) / N := by ring
      rw [e]; refine (abs_sub _ _).trans ((add_le_add b c2).trans (le_of_eq (by ring)))
  have eh0 : 0 < P.et * P.h := by positivity
  have rv : 0 < 1 / v := by positivity
  set U := 1 / P.w with hU
  have U0 : 0 < U := by positivity
  have LhU : K2 * (L * P.h * U) ≤ K2 * L * (P.et * U) := by
    calc _ = K2 * L * (P.h * U) := by ring
      _ ≤ _ := by gcongr
  have LhU1 : K2 * (L * P.h * U) ≤ 1 / 2 * U := by
    calc _ = K2 * L * P.h * U := by ring
      _ ≤ K2 * L * d * U := by gcongr
      _ ≤ _ := by gcongr
  have dU : ∀ k, k / P.w = k * U := fun k => div_eq_mul_one_div _ _
  have dU2 : ∀ k, k / P.w ^ 2 = k * U ^ 2 := fun k => by rw [hU, one_div_pow, ← div_eq_mul_one_div]
  have dU3 : ∀ k, k / P.w ^ 3 = k * U ^ 3 := fun k => by rw [hU, one_div_pow, ← div_eq_mul_one_div]
  have sum4 : (1 / (m:ℝ) + 1 / N) / v ≤ 4 * (1 / v) * U := by
    rw [div_eq_mul_one_div]
    calc _ ≤ (2 * U + 2 * U) * (1 / v) := by gcongr
      _ = _ := by ring
  have sum0 : 0 < (1 / (m:ℝ) + 1 / N) / v := by positivity
  have hb0 : ∀ y (hy : |y - P.x m| ≤ 3 * P.t), |f0 m N D y - ((D - y) / N - y / m) / v| ≤ 2 * K2 * L ^ 2 * (P.et * P.h) :=
    fun y hy => (fn y hy).2.1.trans e0b
  have small1 : K1 * (P.et * P.h) ≤ 1 / 10 * P.h := by
    have : K1 * P.et ≤ 1 / 10 := by
      have : 0 ≤ K2 * L ^ 2 * d := by positivity
      have : K1 * P.et ≤ K1 * d := by gcongr
      linarith
    calc _ = K1 * P.et * P.h := by ring
      _ ≤ _ := by gcongr
  have small2 : 2 * K2 * L ^ 2 * (P.et * P.h) ≤ 1 / 5 * P.h := by
    have : K2 * L ^ 2 * P.et ≤ 1 / 10 := by
      have : 0 ≤ K1 * d := by positivity
      have : K2 * L ^ 2 * P.et ≤ K2 * L ^ 2 * d := by gcongr
      linarith
    calc _ = 2 * (K2 * L ^ 2 * P.et) * P.h := by ring
      _ ≤ 2 * (1 / 10) * P.h := by gcongr
      _ = _ := by ring
  have hKd : 4 * K * P.h ≤ 1 := by
    calc 4 * K * P.h ≤ 4 * K * d := by gcongr
      _ ≤ 1 := by linarith [mul_pos K0 d0]
  have iwh : 1 / (P.w * P.h ^ 2) ≤ P.et := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ w0] at iw; linarith
  refine ⟨⟨k1, h0, by linarith, by linarith [B.w3], ?_, fun y hy => (dWgb (fn y (I3 y hy)).1).1, fun y hy => (dWgb (fn y (I3 y hy)).1).2,
    fun y hy => df0 (fn y (I3 y hy)).1, fun y hy => df1 (fn y (I3 y hy)).1, fun y hy => df2 (fn y (I3 y hy)).1,
    fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩, hKd, ?_, ?_, B.tw, e0, iw, by linarith, tlo, thi, hsg.trans sg2, by linarith, fun y hy => ⟨(fn y (I3 y hy)).1, (prop1 y (I3 y hy)).1.trans (mul_le_mul_of_nonneg_right (by linarith) h0.le),
    (prop1 y (I3 y hy)).2.trans (mul_le_mul_of_nonneg_right (by linarith) h0.le)⟩, mn, cN, m2, mhi, N2,
    (by have h1 := (abs_le.1 W.mw).2; have h2 := mul_le_mul_of_nonneg_right (ed.trans d100) w0.le; linarith),
    mem, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [div_le_iff₀ w0] at iw
    have := mul_le_of_le_one_left (mul_pos w0 (pow_pos h0 2)).le et1; linarith
  · -- lower bound
    have g := (abs_le.1 (hb0 y (I3 y hy))).1
    obtain ⟨a, b⟩ := pr (y - P.x m)
    rw [add_sub_cancel] at a b
    have a := (abs_le.1 a).2; have b := (abs_le.1 b).1
    have s1 : (y - P.x m) * (1 / m + 1 / N) ≤ 1 / 2 * P.h := by
      have hs : y - P.x m ≤ P.t / (16 * r) := by linarith [hy.2]
      calc _ ≤ (P.t:ℝ) / (16 * r) * (1 / m + 1 / N) := by gcongr
        _ ≤ P.t / (16 * r) * (2 * U + 2 * U) := by gcongr
        _ = P.t * U / (4 * r) := by field_simp; ring
        _ ≤ 2 * r * P.h / (4 * r) := by gcongr
        _ = _ := by field_simp; ring
    have s2 : (y - P.x m) * (1 / m + 1 / N) = (y - P.x m) / m + (y - P.x m) / N := by ring
    have s3 : P.h ≤ (D - y) / N - y / m := by linarith
    have s4 : 4 * P.h ≤ ((D - y) / N - y / m) / v := by
      rw [le_div_iff₀ v0]; have := mul_le_mul_of_nonneg_left v4 h0.le; linarith
    have s5 : P.h / K ≤ P.h := div_le_self h0.le k1
    linarith
  · have g := (abs_le.1 (hb0 y (I3 y hy))).2
    obtain ⟨a, b⟩ := prop1 y (I3 y hy)
    have a := (abs_le.1 a).1; have b := (abs_le.1 b).2
    have s4 : ((D - y) / N - y / m) / v ≤ 2 * L * (1 / v) * P.h := by
      rw [div_eq_mul_one_div]
      calc _ ≤ (2 * (L * P.h)) * (1 / v) := by gcongr; linarith
        _ = _ := by ring
    have s5 : 2 * K2 * L ^ 2 * (P.et * P.h) ≤ 2 * K2 * L ^ 2 * P.h := by gcongr; exact mul_le_of_le_one_left h0.le et1
    calc _ ≤ (2 * K2 * L ^ 2 + 2 * L * (1 / v)) * P.h := by linarith
      _ ≤ _ := by gcongr
  · have g := (abs_le.1 (fn y (I3 y hy)).2.2.1).2
    have s1 : 1 / 2 * U ≤ 1 / (m:ℝ) := by
      calc 1 / 2 * U = 1 / (2 * P.w) := by rw [hU]; field_simp
        _ ≤ _ := one_div_le_one_div_of_le m0 mhi
    have s2 : 2 * U ≤ (1 / (m:ℝ) + 1 / N) / v := by
      rw [le_div_iff₀ v0]; have := mul_le_mul_of_nonneg_left v4 U0.le; linarith
    have s3 : 1 / (K * P.w) ≤ U := by rw [hU]; gcongr; exact le_mul_of_one_le_left w0.le k1
    linarith
  · have g := abs_le.1 (fn y (I3 y hy)).2.2.1
    have s1 : (4 * (1 / v) + K2 * L) * U ≤ K * U := by gcongr
    have s2 : K2 * L * (P.et * U) ≤ K2 * L * U := by gcongr; exact mul_le_of_le_one_left U0.le et1
    rw [dU, abs_le]; constructor <;> linarith
  · have g := (fn y (I3 y hy)).2.2.2.1
    have s1 : |(1 - 2 * q) * ((1 / (m:ℝ)) ^ 2 - (1 / (N:ℝ)) ^ 2) / v ^ 2| ≤ 4 * (1 / v) ^ 2 * U ^ 2 := by
      have e : (1 - 2 * q) * ((1 / (m:ℝ)) ^ 2 - (1 / (N:ℝ)) ^ 2) / v ^ 2
          = (1 - 2 * q) * ((1 / (m:ℝ)) ^ 2 - (1 / (N:ℝ)) ^ 2) * (1 / v) ^ 2 := by field_simp
      have t1 : |(1 / (m:ℝ)) ^ 2 - (1 / (N:ℝ)) ^ 2| ≤ (2 * U) ^ 2 := by
        have p1 : (1 / (m:ℝ)) ^ 2 ≤ (2 * U) ^ 2 := by gcongr
        have p2 : (1 / (N:ℝ)) ^ 2 ≤ (2 * U) ^ 2 := by gcongr
        have p3 : 0 < (1 / (m:ℝ)) ^ 2 := by positivity
        have p4 : 0 < (1 / (N:ℝ)) ^ 2 := by positivity
        rw [abs_le]; constructor <;> linarith
      rw [e, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * q), abs_of_pos (pow_pos rv 2)]
      calc _ ≤ 1 * (2 * U) ^ 2 * (1 / v) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have s2 : K2 * (L * P.h * U ^ 2) ≤ K2 * L * U ^ 2 := by
      calc _ = K2 * L * P.h * U ^ 2 := by ring
        _ ≤ K2 * L * 1 * U ^ 2 := by gcongr; linarith
        _ = _ := by ring
    rw [dU2]
    have e : f2 m N D y = (f2 m N D y - (1 - 2 * q) * ((1 / (m:ℝ)) ^ 2 - (1 / (N:ℝ)) ^ 2) / v ^ 2)
        + (1 - 2 * q) * ((1 / (m:ℝ)) ^ 2 - (1 / (N:ℝ)) ^ 2) / v ^ 2 := by ring
    rw [e]; refine (abs_add_le _ _).trans ((add_le_add (g.trans s2) s1).trans ?_)
    have x1 : 0 < 4 * (1 / v) ^ 2 + K2 := by positivity
    calc _ = (4 * (1 / v) ^ 2 + K2 * L) * U ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · have g := (fn y (I3 y hy)).2.2.2.2
    rw [dU3]
    have x1 : 0 < 8 * (1 / v) ^ 2 + K2 * L := by positivity
    refine g.trans ?_
    gcongr; linarith
  · -- the tail
    have e1 : (P.w⁻¹) ^ 100 = Real.exp (-(100 * Real.log P.w)) := by
      have e : Real.exp (100 * Real.log P.w) = P.w ^ 100 := by
        have := Real.exp_nat_mul 100 (Real.log P.w)
        rw [Real.exp_log w0, Nat.cast_ofNat] at this; exact this
      rw [Real.exp_neg, inv_pow, e]
    rw [e1, Real.exp_le_exp]
    have l1 := B.lw
    have l2 : 100 * (C * P.sg ^ 2 * (P.w * P.h ^ 2)) ≤ 1 / K * (P.w * P.h ^ 2) := by
      have : 100 * C * K * P.sg ^ 2 ≤ 1 := by
        have a1 : P.sg ^ 2 ≤ d := by
          have : P.sg ≤ d := sge.trans ed
          rw [sq]; exact (mul_le_of_le_one_right s0.le (by linarith)).trans this
        calc 100 * C * K * P.sg ^ 2 ≤ 100 * C * K * d := by gcongr
          _ ≤ 1 := by linarith [mul_pos (mul_pos hC0 K0) d0]
      calc _ = 100 * C * K * P.sg ^ 2 * (1 / K * (P.w * P.h ^ 2)) := by field_simp
        _ ≤ 1 * (1 / K * (P.w * P.h ^ 2)) := by gcongr
        _ = _ := one_mul _
    have l3 : 1 / K * (P.w * P.h ^ 2) ≤ P.h / K * (P.t + 1) := by
      have : P.h * P.w ≤ P.t + 1 := by have := mul_le_mul_of_nonneg_right hr3 (mul_pos h0 w0).le; linarith
      calc _ = P.h / K * (P.h * P.w) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  · rw [er]
    have : 2 * P.et ≤ K * P.et := by gcongr; linarith [show 0 < 2 * K1 * (1 / v) + 2 * K2 * L ^ 2 + 48 * r * (1 / v) by positivity]
    linarith
  · calc K * P.et ≤ K * d := by gcongr
      _ ≤ 1 := by linarith [mul_pos K0 d0]
  · obtain ⟨a, b⟩ := va z hz
    have : (K1 + 24 * r) * (P.et * P.h) ≤ K * (P.et * P.h) := by
      gcongr; linarith [show 0 < 2 * K1 * (1 / v) + 2 * K2 * L ^ 2 + 48 * r * (1 / v) by positivity]
    exact ⟨a.trans this, b.trans this⟩
  · obtain ⟨a, b⟩ := va z hz
    have g := hb0 z (I6 z hz)
    have e : f0 m N D z - 2 * P.h / v = (f0 m N D z - ((D - z) / N - z / m) / v)
        + (((D - z) / N - (q + P.h)) - (z / m - (q - P.h))) * (1 / v) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos rv]
    calc _ ≤ 2 * K2 * L ^ 2 * (P.et * P.h) + ((K1 + 24 * r) * (P.et * P.h) + (K1 + 24 * r) * (P.et * P.h)) * (1 / v) := by
          gcongr; exact (abs_sub _ _).trans (add_le_add b a)
      _ = (2 * K1 * (1 / v) + 2 * K2 * L ^ 2 + 48 * r * (1 / v)) * (P.et * P.h) := by ring
      _ ≤ _ := by gcongr; linarith
  · refine (fn z (I6 z hz)).2.2.1.trans (LhU.trans ?_)
    calc _ ≤ K * (P.et * U) := by gcongr; linarith
      _ = _ := rfl
  · refine (fn z (I6 z hz)).2.2.2.1.trans ?_
    have x1 : 0 < 8 * (1 / v) ^ 2 + K2 := by positivity
    calc K2 * (L * P.h * U ^ 2) = K2 * L * (P.h * U ^ 2) := by ring
      _ ≤ K * (P.et * U ^ 2) := by gcongr; linarith
      _ = _ := by rw [hU, one_div_pow]

end Corner
