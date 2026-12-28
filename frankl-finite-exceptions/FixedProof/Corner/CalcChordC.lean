module

public import FixedProof.Corner.CalcChordB

@[expose] public section

/-! Lemma 10 (c): `chord`. -/
open Finset
namespace Corner

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Lemma 10 (c), without the window condition at width `s + 1` -/
theorem chord_gen (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ s D, P.Win s D → ∀ z l, P.Rk s z → P.Rk s (z - l) →
    0 ≤ l → l ≤ 1 + 1 / P.w →
    |P.Hc s D l z - (1 - l) * P.H s D z + P.h * l * (1 - l)| ≤ C * P.et * P.h * l * |1 - l| + C * P.chi := by
  obtain ⟨C₀, K, E, -, hK, hE, HF⟩ := fac_ev r
  obtain ⟨M, hM, HN⟩ := nb_all K hK
  set CW := 8 * K + 8 with hCW'
  have hCW : 1 ≤ CW := by rw [hCW']; linarith
  set C₁ := K * (4 * E + 22 + CW) + 7 * M with hC₁
  have KE : 0 ≤ K * (4 * E + 22) := by positivity
  have KC : CW ≤ K * CW := le_mul_of_one_le_left (by linarith) hK
  have C₁1 : 1 ≤ C₁ := by linarith
  have MC : M ≤ C₁ := by linarith
  have CWC : CW ≤ C₁ := by linarith
  set δ := min (1 / 2000) (1 / (64 * C₁)) with hδ
  have δ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨8 * C₁ + 64, by linarith, (HF δ δ0).imp fun P F => fun s D hw z l hz _ l0 lL => ?_⟩
  have d1 : δ ≤ 1 / 2000 := min_le_left _ _
  have ed : P.et ≤ 1 / (64 * C₁) := F.B.ed.trans (min_le_right _ _)
  have Ce : C₁ * P.et ≤ 1 / 64 := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 64 * C₁)).1 ed
    linarith
  have wf := F.wf (F.win0 d1 hw)
  have wf' := F.wf (F.win1 d1 hw)
  have sm := wf.sm
  have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0; have he := sm.he; have Ke := sm.Ke
  have e2 := sm.e2; have h1 := sm.h1
  have Me : M * P.et ≤ 1 / 64 := (mul_le_mul_of_nonneg_right MC e0.le).trans Ce
  have CWe : CW * P.et ≤ 1 / 64 := (mul_le_mul_of_nonneg_right CWC e0.le).trans Ce
  have Mh : M * P.h ≤ 1 / 64 := (mul_le_mul_of_nonneg_left he (by linarith)).trans Me
  have Ee : E * P.et ≤ 1 / 16 := by have := F.Ee; linarith
  have ew := F.ew d1
  have w100 : 100 ≤ P.w := by nlinarith
  have eb := wf.eb
  have et0 := wf.et0
  have hz2 : |z - P.x s| ≤ 2 * P.et * P.t := hz
  have hz6 : |z - P.x s| ≤ 6 * P.et * P.t := hz2.trans (by linarith)
  have z1 := F.rk d1 hz
  have hf := F.hf (F.win1 d1 hw) z1.le
  have N0 : Nb M P s D z := HN r P s D z wf (by linarith) (hz2.trans (by linarith))
  have N1 : Nb M P (s + 1) D z := HN r P (s + 1) D z wf' (by linarith) (z1.le.trans (by linarith))
  have A0 := N0.pos
  have A'0 := N1.pos
  set A := P.W s D z with hA
  set A' := P.W (s + 1) D z with hA'
  have AA : |A' - A| ≤ CW * P.et * A := by
    have nm := near_m wf wf' (hz2.trans (by linarith))
    have Kh := sm.Kh
    have r3 := sm.r3
    have K0 : 0 ≤ K := by linarith
    have q1 : (1:ℝ) / r / 100 ≤ 1 / 300 := by
      have : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
      linarith
    have d1 : |Real.log A' - Real.log A| ≤ 1 := nm.trans (by nlinarith)
    have ex := exp_sub_one_le d1
    have ee : Real.exp (Real.log A' - Real.log A) = A' / A := by rw [Real.exp_sub, Real.exp_log A'0, Real.exp_log A0]
    rw [ee] at ex
    have : A' - A = (A' / A - 1) * A := by field_simp
    rw [this, abs_mul, abs_of_pos A0]
    have : 2 * |Real.log A' - Real.log A| ≤ CW * P.et := by
      rw [hCW']
      have : (4 * K + 4) * P.h ≤ (4 * K + 4) * P.et := mul_le_mul_of_nonneg_left he (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_right (ex.trans this) A0.le
  have AA' := abs_le.1 AA
  have CWA : CW * P.et * A ≤ 1 / 64 * A := mul_le_mul_of_nonneg_right CWe A0.le
  have A2 : A' ≤ 2 * A := by linarith
  have A12 : A / 2 ≤ A' := by linarith
  -- `q`, `v`, `λ`
  have r3 := sm.r3
  set q : ℝ := 1 / (r:ℝ) with hq
  have q0 : 0 < q := by rw [hq]; positivity
  have q3 : q ≤ 1 / 3 := by rw [hq]; exact one_div_le_one_div_of_le (by norm_num) r3
  have v0 : 0 < P.v := by rw [Dat.v]; exact mul_pos q0 (by linarith)
  have hv : P.lm * P.v = 2 * P.h := by rw [Dat.lm, div_mul_cancel₀ _ v0.ne']
  have ev : P.v = q * (1 - q) := rfl
  obtain ⟨lm0, lmK⟩ := wf.lmb
  -- `b(z)`
  set b₀ := (D - z) / ((P.n - s : ℕ) : ℝ) with hb₀
  have va := abs_le.1 (wf.va z hz6).2
  have Keh : K * (P.et * P.h) ≤ P.h := by nlinarith
  have bq : |q - b₀| ≤ 2 * P.h := by rw [abs_le]; constructor <;> linarith
  have b1 : |b₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  -- `H₀`
  set H₀ := P.H s D z with hH₀
  have Hm := hf.mem
  have Hn := abs_le.1 hf.near
  have Eeh : E * (P.et * P.h) ≤ P.h := by nlinarith
  -- the curve `Y`
  set L := 1 + 1 / P.w with hL
  have iw : 1 / P.w ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) w100
  have iw0 : 0 < 1 / P.w := by positivity
  have L1 : 1 ≤ L := by linarith
  have dom : ∀ x ∈ Set.Icc (0:ℝ) L, 0 ≤ x ∧ x ≤ 2 ∧ |1 - x| ≤ 1 := fun x hx => by
    refine ⟨hx.1, by linarith [hx.2], ?_⟩
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  set Y : ℝ → ℝ := fun x => z + (1 - x) * H₀ - P.h * (x * (1 - x)) with hY
  have hY2 : ∀ x ∈ Set.Icc (0:ℝ) L, |Y x - z| ≤ 2 := fun x hx => by
    obtain ⟨x0, x2, x1⟩ := dom x hx
    have p1 : |(1 - x) * H₀| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg Hm.1]
      calc |1 - x| * H₀ ≤ 1 * 1 := mul_le_mul x1 Hm.2 Hm.1 zero_le_one
        _ = 1 := one_mul 1
    have p2 : |P.h * (x * (1 - x))| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_nonneg x0]
      have : x * |1 - x| ≤ 2 * 1 := mul_le_mul x2 x1 (abs_nonneg _) (by norm_num)
      calc P.h * (x * |1 - x|) ≤ 1 / 300 * (2 * 1) := mul_le_mul h1 this (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    have e : Y x - z = (1 - x) * H₀ - P.h * (x * (1 - x)) := by rw [hY]; ring
    rw [e]
    calc _ ≤ |(1 - x) * H₀| + |P.h * (x * (1 - x))| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hY3 : ∀ x ∈ Set.Icc (0:ℝ) L, |Y x - z| ≤ 3 := fun x hx => (hY2 x hx).trans (by norm_num)
  have hl3 : ∀ x ∈ Set.Icc (0:ℝ) L, |z - x - z| ≤ 3 := fun x hx => by
    obtain ⟨x0, x2, -⟩ := dom x hx
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg x0]; linarith
  have dY : ∀ x, HasDerivAt Y (-(H₀ + P.h - 2 * P.h * x)) x := fun x => by
    have i := hasDerivAt_id' x
    refine ((((i.const_sub 1).mul_const H₀).const_add z).fun_sub ((i.fun_mul (i.const_sub 1)).const_mul P.h)).congr_deriv ?_
    ring
  have dz : ∀ x, HasDerivAt (fun y : ℝ => z - y) (-1) x := fun x => (hasDerivAt_id' x).const_sub z
  set G : ℝ → ℝ := fun x => P.F (s + 1) D (Y x) - (P.F s D z - b₀ * (P.F s D z - P.F s D (z - x))) with hG
  set G1 : ℝ → ℝ := fun x => P.F1 (s + 1) D (Y x) * (-(H₀ + P.h - 2 * P.h * x)) + b₀ * P.F1 s D (z - x) with hG1
  set G2 : ℝ → ℝ := fun x => P.F2 (s + 1) D (Y x) * (H₀ + P.h - 2 * P.h * x) ^ 2 + P.F1 (s + 1) D (Y x) * (2 * P.h)
    - b₀ * P.F2 s D (z - x) with hG2
  have dG : ∀ x ∈ Set.Icc (0:ℝ) L, HasDerivAt G (G1 x) x := fun x hx => by
    have a1 := (N1.dF (Y x) (hY3 x hx)).1.comp x (dY x)
    have a2 := (N0.dF (z - x) (hl3 x hx)).1.comp x (dz x)
    refine (a1.fun_sub ((a2.const_sub (P.F s D z)).const_mul b₀ |>.const_sub (P.F s D z))).congr_deriv ?_
    rw [hG1]; simp only [Function.comp_apply]; ring
  have dG1 : ∀ x ∈ Set.Icc (0:ℝ) L, HasDerivAt G1 (G2 x) x := fun x hx => by
    have a1 := (N1.dF (Y x) (hY3 x hx)).2.1.comp x (dY x)
    have a2 := (N0.dF (z - x) (hl3 x hx)).2.1.comp x (dz x)
    have da : HasDerivAt (fun y : ℝ => -(H₀ + P.h - 2 * P.h * y)) (2 * P.h) x := by
      refine ((((hasDerivAt_id' x).const_mul (2 * P.h)).const_sub (H₀ + P.h)).fun_neg).congr_deriv ?_; ring
    refine ((a1.fun_mul da).fun_add (a2.const_mul b₀)).congr_deriv ?_
    rw [hG2]; simp only [Function.comp_apply]; ring
  have bG2 : ∀ x ∈ Set.Icc (0:ℝ) L, |G2 x| ≤ C₁ * P.et * P.h * A := fun x hx => by
    obtain ⟨x0, x2, x1⟩ := dom x hx
    have aq : |H₀ + P.h - 2 * P.h * x - q| ≤ (E + 5) * P.h := by
      rw [abs_le]; constructor <;> nlinarith
    have a1 : |H₀ + P.h - 2 * P.h * x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    exact chord_dd hv ev h0 he A0 (by linarith) (by linarith) lm0 lmK q0.le (by linarith) b1 bq AA A2 A'0.le aq a1
      (N1.bF2 (Y x) (hY3 x hx)) (N1.bF1 (Y x) (hY3 x hx)) (N0.bF2 (z - x) (hl3 x hx))
  -- the two values
  have G0 : G 0 = 0 := by
    have : Y 0 = z + H₀ := by rw [hY]; ring
    rw [hG]; simp only
    rw [this, sub_zero, hf.eq]; ring
  have cN := wf.cN
  have mz := wf.mem z hz6
  have tl := wf.S.om_tail mz
  have tp := wf.S.om_pos mz (le_refl (P.t + 1))
  set Wl := P.W s D (z - (P.t + 1 : ℕ)) with hWl
  have Wl0 : 0 ≤ Wl := by
    have : Wl = om (P.W s D) z (P.t + 1) * A := by rw [om, ← hA, hWl]; field_simp
    rw [this]; exact mul_nonneg tp.le A0.le
  have Wlc : Wl ≤ P.chi * A := by
    have : Wl = om (P.W s D) z (P.t + 1) * A := by rw [om, ← hA, hWl]; field_simp
    rw [this]
    have : om (P.W s D) z (P.t + 1) ≤ P.chi := tl.trans (by
      rw [Dat.chi, inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num)))
    exact mul_le_mul_of_nonneg_right this A0.le
  have Nn : (P.w / 2 : ℝ) ≤ (P.n : ℝ) - s := by rw [← cN]; exact wf.N2
  have tN : ((P.t + 1 : ℕ) : ℝ) / ((P.n : ℝ) - s) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; push_cast; linarith [wf.tw]
  have tN0 : 0 ≤ ((P.t + 1 : ℕ) : ℝ) / ((P.n : ℝ) - s) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have G1v : |G 1| ≤ 4 * P.chi * A := by
    have Y1 : Y 1 = z := by rw [hY]; ring
    have e : G 1 = Wl * (((P.t + 1 : ℕ) : ℝ) / ((P.n : ℝ) - s)) := by
      rw [hG]; simp only
      rw [Y1, F_step P wf.mn, F_sub_one, hb₀, cN, ← hA, ← hWl]
      have : (P.n : ℝ) - s ≠ 0 := by linarith
      field_simp; ring
    rw [e, abs_mul, abs_of_nonneg Wl0, abs_of_nonneg tN0]
    calc Wl * (((P.t + 1 : ℕ) : ℝ) / ((P.n : ℝ) - s)) ≤ P.chi * A * 4 := mul_le_mul Wlc tN tN0 (mul_nonneg (by rw [Dat.chi]; positivity) A0.le)
      _ = _ := by ring
  -- two zeros
  have key := two_zeros' (f := fun x => G x - x * G 1) (f1 := fun x => G1 x - G 1) (f2 := G2) L1
    (fun x hx => ((dG x hx).fun_sub ((hasDerivAt_id' x).mul_const (G 1))).congr_deriv (by ring))
    (fun x hx => ((dG1 x hx).fun_sub (hasDerivAt_const x (G 1))).congr_deriv (by ring)) bG2
    (by show G 0 - 0 * G 1 = 0; rw [G0]; ring) (by show G 1 - 1 * G 1 = 0; ring) l ⟨l0, lL⟩
  obtain ⟨-, l2, l1'⟩ := dom l ⟨l0, lL⟩
  set X := C₁ * P.et * P.h * A * (l * |1 - l|) + 8 * P.chi * A with hX
  have ch0 : 0 ≤ P.chi := by rw [Dat.chi]; positivity
  have GX : |G l| ≤ X := by
    have : |l * G 1| ≤ 2 * (4 * P.chi * A) := by
      rw [abs_mul, abs_of_nonneg l0]; exact mul_le_mul l2 G1v (abs_nonneg _) (by norm_num)
    have := abs_sub_le (G l) (l * G 1) 0
    simp only [sub_zero] at this
    rw [hX]; linarith
  -- solve
  have NY : Nb M P (s + 1) D (Y l) := HN r P (s + 1) D (Y l) wf' (by linarith) (by
    have := hY2 l ⟨l0, lL⟩; have := abs_le.1 this; have := abs_le.1 z1.le
    rw [abs_le]; constructor <;> linarith)
  have WY := abs_le.1 (N1.W3 (Y l) (hY3 l ⟨l0, lL⟩))
  have MhA : M * P.h * A' ≤ 1 / 64 * A' := mul_le_mul_of_nonneg_right Mh A'0.le
  have WY4 : A / 4 ≤ P.W (s + 1) D (Y l) := by linarith [WY.1]
  have X0 : 0 ≤ X := (abs_nonneg _).trans GX
  have chi1 : P.chi ≤ 1 / 100 := by
    rw [Dat.chi]
    calc (P.w ^ 60)⁻¹ ≤ P.w⁻¹ := inv_anti₀ w0 (by
          calc P.w = P.w ^ 1 := (pow_one _).symm
            _ ≤ P.w ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = 1 / P.w := (one_div _).symm
      _ ≤ 1 / 100 := iw
  have X38 : X ≤ 3 / 8 * A := by
    have : l * |1 - l| ≤ 2 := by nlinarith [abs_nonneg (1 - l)]
    have a : C₁ * P.et * P.h ≤ 1 / 64 * (1 / 300) := mul_le_mul Ce h1 h0.le (by norm_num)
    have b : C₁ * P.et * P.h * (l * |1 - l|) ≤ 1 / 64 * (1 / 300) * 2 :=
      mul_le_mul a this (mul_nonneg l0 (abs_nonneg _)) (by norm_num)
    have : C₁ * P.et * P.h * A * (l * |1 - l|) = C₁ * P.et * P.h * (l * |1 - l|) * A := by ring
    have c := mul_le_mul_of_nonneg_right b A0.le
    have d := mul_le_mul_of_nonneg_right chi1 A0.le
    rw [hX]; linarith
  set e := 8 * X / A with he'
  have e0' : 0 ≤ e := by positivity
  have e3 : e ≤ 3 := by rw [he', div_le_iff₀ A0]; linarith
  have hT : |(P.F s D z - b₀ * (P.F s D z - P.F s D (z - l))) - P.F (s + 1) D (Y l)| ≤ e * P.W (s + 1) D (Y l) / 2 := by
    rw [abs_sub_comm]
    have : X ≤ e * P.W (s + 1) D (Y l) / 2 := by
      have k : X = e * (A / 4) / 2 := by rw [he']; field_simp; ring
      rw [k]; gcongr
    exact GX.trans this
  obtain ⟨c', hc', Fc'⟩ := NY.solve (by linarith) e0' e3 hT
  have hc3 : |c' - P.x (s + 1)| ≤ 3 * P.et * P.t := by
    have := abs_le.1 hc'; have := abs_le.1 (hY2 l ⟨l0, lL⟩); have := abs_le.1 z1.le
    rw [abs_le]; constructor <;> linarith
  have rad := wf'.rad_eq hc3
  have hHc : P.Hc s D l z = c' - z := by
    rw [Dat.Hc, ← hb₀, ← Fc', rad]
  rw [hHc]
  have e1 : c' - z - (1 - l) * H₀ + P.h * l * (1 - l) = c' - Y l := by rw [hY]; ring
  rw [e1]
  have ee : e = 8 * C₁ * P.et * P.h * (l * |1 - l|) + 64 * P.chi := by rw [he', hX]; field_simp; ring
  rw [ee] at hc'
  have p : 0 ≤ P.et * P.h * l * |1 - l| := by positivity
  have : 8 * C₁ * P.et * P.h * (l * |1 - l|) ≤ (8 * C₁ + 64) * P.et * P.h * l * |1 - l| := by nlinarith
  have : 64 * P.chi ≤ (8 * C₁ + 64) * P.chi := by nlinarith
  linarith

/-- Lemma 10 (c): the chord in `l` -/
theorem chord (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ s D, P.Win s D → P.Win (s + 1) D → ∀ z l, P.Rk s z → P.Rk s (z - l) →
    0 ≤ l → l ≤ 1 + 1 / P.w →
    |P.Hc s D l z - (1 - l) * P.H s D z + P.h * l * (1 - l)| ≤ C * P.et * P.h * l * |1 - l| + C * P.chi := by
  obtain ⟨C, hC, H⟩ := chord_gen r
  exact ⟨C, hC, H.imp fun P h s D hw _ => h s D hw⟩
end Corner
