module

public import FixedProof.Corner.CalcTD
public import FixedProof.Corner.CalcRowC

@[expose] public section

/-! Lemma 11 (e): the three bounds on the row error `T = X - z - H_l(z)`, `row_T` of the interface `IfRow`. -/
open Finset
namespace Corner

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **Lemma 11 (e)**, a little sharper: the third bound with absolute value -/
theorem row_T_abs (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ s D u v z l, P.Row s D u v z l → ∀ X, P.RowX s D u v X →
    |X - z - P.Hc s D l z| ≤ C * P.et * P.h * l + C * P.chi ∧
    |X - z - P.Hc s D l z| ≤ C * P.h * |1 - l| + C * P.chi ∧
    |X - z - P.Hc s D l z - 2 * (P.h / (P.v * ((P.n - s : ℕ) : ℝ))) * (P.Qrow s D u z / P.W s D z)| ≤
      C * P.et * P.h * |1 - l| + C * P.chi ∧
    -(P.chi) ≤ 8 * r * (P.h / (P.v * ((P.n - s : ℕ) : ℝ))) * (P.Qrow s D u z / P.W s D z) := by
  obtain ⟨K, K₂, M, C, B, hK, hK₂, hM, hC, hB, H⟩ := rw_ev r
  obtain ⟨C₀, K', E, hC₀, hK', hE, HF⟩ := fac_ev r
  obtain ⟨M', hM', HN⟩ := nb_all K' hK'
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = 2 * (4 * K' + 4) := ⟨_, rfl⟩
  have A00 : 0 < A0 := by rw [hA0]; positivity
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = K₂ * (C + 40 * r * K + 4 * K + 8 * K ^ 2) * B + 10 * r * B + 16 := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by
    have : 0 ≤ K₂ * (C + 40 * r * K + 4 * K + 8 * K ^ 2) * B + 10 * r * B := by positivity
    linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * M' + 3 * A0 := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have A5 : 0 < K * (B + 2) + A := by positivity
  have GA : 0 ≤ 2 * G * (K * (B + 2) + A) := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 120 * r + 12 + 6 * (K * (B + 2) + A) + (2 * A + 2 * G * (K * (B + 2) + A)) := ⟨_, rfl⟩
  have z1 : 120 * (r:ℝ) ≤ Z := by rw [hZ]; linarith
  have z2 : 12 ≤ Z := by rw [hZ]; linarith
  have z3 : 6 * (K * (B + 2) + A) ≤ Z := by rw [hZ]; linarith
  have z4 : 2 * A + 2 * G * (K * (B + 2) + A) ≤ Z := by rw [hZ]; linarith
  have Z0 : 0 < Z := by linarith
  refine ⟨Z, by linarith, ?_⟩
  set δ := 1 / (2000 * M' * A0) with hδ
  have A8 : 8 ≤ A0 := by rw [hA0]; linarith
  have p : 0 < 2000 * M' * A0 := by positivity
  have δ0 : 0 < δ := by positivity
  have MA : 1 ≤ M' * A0 := one_le_mul_of_one_le_of_one_le hM' (by linarith)
  refine (H.and (HF δ δ0)).imp fun P hP => ?_
  obtain ⟨⟨hM2, hBe, he3, hew, H⟩, F⟩ := hP
  have e0 := F.B.t0; have ed := F.B.ed; have h0 := F.B.h0; have he := F.B.h_e
  have pe : 2000 * (M' * A0) * P.et ≤ 1 := by
    calc 2000 * (M' * A0) * P.et ≤ 2000 * M' * A0 * δ := by rw [← mul_assoc]; gcongr
      _ = 1 := by rw [hδ]; field_simp
  have Me : 2000 * M' * P.et ≤ 1 := by
    have : M' * P.et ≤ M' * A0 * P.et := by gcongr; exact le_mul_of_one_le_right (by linarith) (by linarith)
    linarith
  have Ae : 2000 * A0 * P.et ≤ 1 := by
    have : A0 * P.et ≤ M' * A0 * P.et := by gcongr; exact le_mul_of_one_le_left A00.le hM'
    linarith
  have M'h : 2 * M' * P.h ≤ 1 := by
    have : M' * P.h ≤ M' * P.et := by gcongr
    have : 0 < M' * P.et := by positivity
    linarith
  intro s D u v z l row X hX
  obtain ⟨R, RB⟩ := H s D u v z l row
  have wf := R.pu.wf
  have sm := wf.sm; have w0 := sm.w0; have w1 := sm.w1
  have eb := wf.eb
  have W0 := R.nb.pos
  have ts0 : 0 < P.ts := by rw [Dat.ts]; positivity
  have tch : P.ts ≤ P.chi := le_trans (le_mul_of_one_le_left ts0.le w1) (P.wts w1)
  have tse : P.ts ≤ P.et := by
    have : P.ts ≤ 1 / P.w := by
      rw [Dat.ts, ← one_div]; exact one_div_le_one_div_of_le w0 (le_self_pow₀ w1 (by norm_num))
    exact this.trans (sm.iw1.trans (mul_le_of_le_one_right e0.le (by linarith [sm.h1])))
  have l2 : l ≤ 2 := by
    have : B * P.ts ≤ B * P.et := by gcongr
    linarith [RB.l1]
  obtain ⟨w3, w3'⟩ := row.win.w3 (K := K) e0.le hew
  have wfa := F.wf w3
  have wf1 := F.wf w3'
  have rz := abs_le.1 (show |z - P.x s| ≤ 2 * P.et * P.t from row.rz)
  have xx := F.xx s
  have nb1 := HN r P (s + 1) D z wf1 (by linarith) (by rw [abs_le]; constructor <;> linarith)
  have W0' := nb1.pos
  have near : |P.W (s + 1) D z - P.W s D z| ≤ A0 * P.et * P.W s D z := by
    have n := near_m wfa wf1 (z := z) (by rw [abs_le]; constructor <;> linarith)
    have n1 : (4 * K' + 4) * P.h ≤ 1 := by
      calc (4 * K' + 4) * P.h ≤ A0 * P.et := by rw [hA0]; gcongr; linarith
        _ ≤ 1 := by linarith [mul_pos A00 e0]
    have e : P.W (s + 1) D z - P.W s D z = (Real.exp (Real.log (P.W (s + 1) D z) - Real.log (P.W s D z)) - 1) * P.W s D z := by
      rw [Real.exp_sub, Real.exp_log W0', Real.exp_log W0]; field_simp
    rw [e, abs_mul, abs_of_pos W0]
    gcongr
    refine (exp_sub_one_le (n.trans n1)).trans ?_
    calc _ ≤ 2 * ((4 * K' + 4) * P.h) := by gcongr
      _ = A0 * P.h := by rw [hA0]; ring
      _ ≤ _ := by gcongr
  obtain ⟨t1, t2⟩ := R.T_J RB hM2 l2 wf1 nb1 M'h A00.le (by linarith [mul_pos A00 e0]) near hX
  have J := R.J_main hK hK₂ hC hB RB
  rw [← hAd] at J
  rw [← hG] at t2
  obtain ⟨b1, b2, b3⟩ := R.T_bounds hK hB RB hM2 l2 A1 G0 J t1 t2
  have l0 := RB.l0
  have ee0 := abs_nonneg (1 - l)
  have ch0 : 0 ≤ P.chi := ts0.le.trans tch
  refine ⟨b1.trans ?_, b2.trans ?_, b3.trans ?_, ?_⟩
  · calc _ ≤ Z * (P.et * P.h * l) + Z * P.chi := by gcongr
      _ = _ := by ring
  · calc _ ≤ Z * (P.h * |1 - l| + P.chi) := by gcongr
      _ = _ := by ring
  · calc _ ≤ Z * (P.et * P.h * |1 - l| + P.chi) := by gcongr
      _ = _ := by ring
  · -- `𝒬 ≥ - 2 w τ W`
    obtain ⟨-, -, v0, v1⟩ := wf.Ds_le
    have N2 := wf.N2
    have N0 : 0 < ((P.n - s : ℕ) : ℝ) := by linarith
    have q := RB.q0
    have ta : P.ta s D z = P.ts * P.W s D z := rfl
    rw [Dat.Qp, ta] at q
    have q' : -(2 * P.w * P.ts) ≤ P.Qrow s D u z / P.W s D z := by
      rw [le_div_iff₀ W0, Qrow_eq]; linarith
    set N := ((P.n - s : ℕ) : ℝ)
    set a := P.h / (P.v * N) with ha
    have a0 : 0 < a := by positivity
    have a1 : a * P.w ≤ 4 * r * P.h := by
      have x : 1 / N * P.w ≤ 2 := by rw [one_div_mul_eq_div, div_le_iff₀ N0]; linarith
      have x0 : 0 ≤ 1 / N * P.w := by positivity
      calc a * P.w = P.h * (1 / P.v) * (1 / N * P.w) := by rw [ha]; field_simp
        _ ≤ P.h * (2 * r) * 2 := by gcongr
        _ = _ := by ring
    have rr : 64 * (r:ℝ) * r * P.h * P.ts ≤ P.chi := by
      have h2 : P.h ≤ P.w := by linarith [sm.h1]
      have r3 := sm.r3
      have x1 : 100 * r * P.et ≤ 1 := by
        have := sm.e1; rw [le_div_iff₀ (by positivity)] at this; linarith
      have x2 : P.h ≤ P.et * P.et := by have := wf.h2; rwa [sq] at this
      have x3 : 64 * (r:ℝ) * r * P.h ≤ 1 := by
        calc 64 * (r:ℝ) * r * P.h ≤ 100 * r * (100 * r) * (P.et * P.et) := by
              have : (0:ℝ) ≤ r * r * P.h := by positivity
              have : (r:ℝ) * r * P.h ≤ r * r * (P.et * P.et) := by gcongr
              linarith
          _ = (100 * r * P.et) * (100 * r * P.et) := by ring
          _ ≤ 1 := by have : 0 ≤ 100 * r * P.et := by positivity
                      nlinarith
      calc _ ≤ 1 * P.ts := by gcongr
        _ ≤ _ := by linarith
    calc -P.chi ≤ -(64 * (r:ℝ) * r * P.h * P.ts) := by linarith
      _ = 8 * r * ((4 * r * P.h) * -(2 * P.ts)) := by ring
      _ ≤ 8 * r * ((a * P.w) * -(2 * P.ts)) := by
          have := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ 2 * P.ts)
          have : 8 * (r:ℝ) * (a * P.w * (2 * P.ts)) ≤ 8 * r * (4 * r * P.h * (2 * P.ts)) := by gcongr
          linarith
      _ = 8 * r * a * -(2 * P.w * P.ts) := by ring
      _ ≤ _ := by gcongr

/-- **Lemma 11 (e)**: `T = X - z - H_l(z)`. Statement of the interface `IfRow`. -/
theorem row_T (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ s D u v z l, P.Row s D u v z l → ∀ X, P.RowX s D u v X →
    |X - z - P.Hc s D l z| ≤ C * P.et * P.h * l + C * P.chi ∧
    |X - z - P.Hc s D l z| ≤ C * P.h * |1 - l| + C * P.chi ∧
    X - z - P.Hc s D l z ≤ (2 + C * P.et) * (P.h / (P.v * ((P.n - s : ℕ) : ℝ))) * (P.Qrow s D u z / P.W s D z)
      + C * P.et * P.h * |1 - l| + C * P.chi := by
  obtain ⟨C, hC, H⟩ := row_T_abs r
  obtain ⟨C₀, -, HB⟩ := base_ev r
  refine ⟨2 * C, by linarith, (H.and (HB 1 one_pos)).imp fun P ⟨H, F⟩ => fun s D u v z l row X hX => ?_⟩
  obtain ⟨a, b, c, d⟩ := H s D u v z l row X hX
  have e0 := F.t0; have e1 := F.ed; have h0 := F.h0
  have ch0 : 0 ≤ P.chi := by
    rw [Dat.chi]; exact inv_nonneg.2 (Even.pow_nonneg (by decide) _)
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast P.r3
  have c := (abs_le.1 c).2
  set q := P.h / (P.v * ((P.n - s : ℕ) : ℝ)) * (P.Qrow s D u z / P.W s D z) with hq
  have d' : -P.chi ≤ 8 * r * q := by rw [hq]; linarith
  have q0 : -(P.chi / 2) ≤ q := by
    by_contra hh; push Not at hh
    have : 8 * r * q ≤ 24 * q := by nlinarith
    linarith
  -- `C η q ≥ - C χ / 2`
  have f : -(C * P.chi / 2) ≤ C * P.et * q := by
    have x : C * P.et * (P.chi / 2) ≤ C * 1 * (P.chi / 2) := by gcongr
    have : C * P.et * (-(P.chi / 2)) ≤ C * P.et * q := by gcongr
    linarith
  have t1 : 0 ≤ C * P.et * P.h * l + C * P.chi := (abs_nonneg _).trans a
  have t2 : 0 ≤ C * P.h * |1 - l| + C * P.chi := (abs_nonneg _).trans b
  have cc : 0 ≤ C * P.chi := by positivity
  have t3 : 0 ≤ C * P.et * P.h * |1 - l| := by
    positivity
  have c' : X - z - P.Hc s D l z ≤ 2 * q + C * P.et * P.h * |1 - l| + C * P.chi := by rw [hq]; linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have e : (2 + 2 * C * P.et) * (P.h / (P.v * ((P.n - s : ℕ) : ℝ))) * (P.Qrow s D u z / P.W s D z) = 2 * q + 2 * (C * P.et * q) := by
    rw [hq]; ring
  rw [e]
  linarith
end Corner
