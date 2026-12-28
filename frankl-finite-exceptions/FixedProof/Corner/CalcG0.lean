module

public import FixedProof.Corner.CalcTwoD

@[expose] public section

/-! `g` is `O(h²)` at the width `w` for `D = d`. -/
open Finset
namespace Corner

/-- first order value of the kernel with error `O(h²)` (not `O(e h)`) -/
theorem kap_first (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ c : Cf C, ∀ x ∈ Set.Icc (0:ℝ) 1,
    |kap c.t c.W c.Φ c.z x - (1 + (1 / 2 + x) * c.Φ c.z)| ≤ K * c.h ^ 2 := by
  obtain ⟨K, hK, H⟩ := pf_first C hC
  have C0 : 0 < C := by linarith
  refine ⟨4 * K + 20 * C ^ 2, by nlinarith, fun c x hx => ?_⟩
  have h0 := c.h0; have w0 := c.w0
  have hz := c.hz; have hy := c.hy hx
  have h1 : c.h ≤ 1 := c.S.h1
  have p := H _ _ _ _ _ _ _ _ _ _ c.S c.small _ (c.hx hx)
  have iw : 1 / c.w ≤ c.h ^ 2 := by rw [div_le_iff₀ w0]; linarith [c.S.wh]
  have dP := c.S.dPhi hz hy (by linarith [hx.1])
  have lq := c.S.log_quad hz hy (by linarith [hx.1])
  rw [add_sub_cancel_left] at dP lq
  have Cw : C / c.w ≤ C * c.h ^ 2 := by rw [div_eq_mul_one_div]; gcongr
  have Cw0 : 0 ≤ C / c.w := by positivity
  have dP : |c.Φ (c.z + x) - c.Φ c.z| ≤ C * c.h ^ 2 := dP.trans ((mul_le_of_le_one_right Cw0 hx.2).trans Cw)
  have lq : |Real.log (c.W (c.z + x)) - Real.log (c.W c.z) - c.Φ (c.z + x) * x| ≤ C * c.h ^ 2 :=
    lq.trans ((mul_le_of_le_one_right Cw0 (pow_le_one₀ hx.1 hx.2)).trans Cw)
  have ph0 : 0 ≤ c.Φ c.z := (div_nonneg h0.le C0.le).trans (c.S.lo _ hz)
  have ph1 : c.Φ c.z ≤ C * c.h := c.S.hi _ hz
  have sm := c.small
  set u := Real.log (c.W (c.z + x)) - Real.log (c.W c.z) with hu
  have W1 : 0 < c.W (c.z + x) := c.S.pos _ hy
  have W0 : 0 < c.W c.z := c.S.pos _ hz
  have eW : c.W (c.z + x) / c.W c.z = Real.exp u := by rw [hu, Real.exp_sub, Real.exp_log W1, Real.exp_log W0]
  set a := c.Φ c.z with ha
  have ux : |u - a * x| ≤ 2 * C * c.h ^ 2 := by
    have e : u - a * x = (u - c.Φ (c.z + x) * x) + (c.Φ (c.z + x) - a) * x := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hx.1]
    have : |c.Φ (c.z + x) - a| * x ≤ |c.Φ (c.z + x) - a| * 1 := by gcongr; exact hx.2
    linarith
  have h2 : c.h ^ 2 ≤ c.h := by nlinarith
  have ax0 : 0 ≤ a * x := mul_nonneg ph0 hx.1
  have ax1 : a * x ≤ C * c.h := (mul_le_of_le_one_right ph0 hx.2).trans ph1
  have u1 : |u| ≤ 3 * C * c.h := by
    have := abs_le.1 ux
    have : C * c.h ^ 2 ≤ C * c.h := by gcongr
    rw [abs_le]; constructor <;> linarith
  have ex := Real.abs_exp_sub_one_sub_id_le (x := u) (by linarith)
  have u2 : u ^ 2 ≤ 9 * C ^ 2 * c.h ^ 2 := by
    rw [← sq_abs]; calc |u| ^ 2 ≤ (3 * C * c.h) ^ 2 := by gcongr
      _ = _ := by ring
  have E : |Real.exp u - 1 - a * x| ≤ 11 * C ^ 2 * c.h ^ 2 := by
    have e : Real.exp u - 1 - a * x = (Real.exp u - 1 - u) + (u - a * x) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : C * c.h ^ 2 ≤ C ^ 2 * c.h ^ 2 := by gcongr; nlinarith
    linarith
  have G : |pf c.t c.W c.Φ (c.z + x) - 1 - a / 2| ≤ (K + C) * c.h ^ 2 := by
    have e : pf c.t c.W c.Φ (c.z + x) - 1 - a / 2 = (pf c.t c.W c.Φ (c.z + x) - (1 + c.Φ (c.z + x) / 2)) + (c.Φ (c.z + x) - a) / 2 := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    have : 0 ≤ C * c.h ^ 2 := by positivity
    linarith
  rw [kap, eW]
  set p' := pf c.t c.W c.Φ (c.z + x)
  have e : p' * Real.exp u - (1 + (1 / 2 + x) * a) = (p' - 1 - a / 2) * Real.exp u + (1 + a / 2) * (Real.exp u - 1 - a * x) + a / 2 * (a * x) := by ring
  have eu : Real.exp u ≤ 3 := by
    have := (abs_le.1 ex).2
    have : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
    have := (abs_le.1 u1).2
    linarith
  have e0 := Real.exp_pos u
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_of_pos e0, abs_of_nonneg (by positivity : 0 ≤ 1 + a / 2), abs_of_nonneg (by positivity : 0 ≤ a / 2 * (a * x))]
  have t1 : |p' - 1 - a / 2| * Real.exp u ≤ (K + C) * c.h ^ 2 * 3 := by gcongr
  have t2 : (1 + a / 2) * |Real.exp u - 1 - a * x| ≤ 9 / 8 * (11 * C ^ 2 * c.h ^ 2) := by gcongr; linarith
  have t3 : a / 2 * (a * x) ≤ C * c.h / 2 * (C * c.h) := by gcongr
  have t4 : C * c.h ^ 2 ≤ C ^ 2 * c.h ^ 2 := by gcongr; nlinarith
  have t5 : 0 ≤ K * c.h ^ 2 := by positivity
  linarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem g_zero (r : ℕ) (K C : ℝ) (hK : 1 ≤ K) (hC : 1 ≤ C) : ∃ E : ℝ, 1 ≤ E ∧ ∀ (P : Dat r) (s : ℕ), WF K P (s + 1) P.d →
    E * P.et ≤ 1 → |(s:ℝ) - P.w| ≤ 2 → |1 / r - P.a - P.h| ≤ C * P.h ^ 2 → |P.b - 1 / r - P.h| ≤ C * P.h ^ 2 →
    |P.g s P.d| ≤ E * P.h ^ 2 := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, le_rfl, fun P => absurd P.r3 hr⟩
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have q0 : (0:ℝ) < 1 / r := by positivity
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  obtain ⟨E1, hE1, H1⟩ := H_near r K hK
  obtain ⟨K1, hK1, H2⟩ := kap_first K hK
  obtain ⟨K2, hK2, H3⟩ := f_near (c := 1 / (2 * r)) (by positivity)
  have K0 : 0 < K := by linarith
  have C0 : 0 < C := by linarith
  set v : ℝ := 1 / r * (1 - 1 / r) with hv
  have v0 : 0 < v := mul_pos q0 (by linarith)
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = K2 * (K ^ 2 + 1) + (2 * C + 50) * (1 / v) := ⟨_, rfl⟩
  have F0 : 0 < F := by rw [hF]; positivity
  refine ⟨r * (K1 + F + 1000 + 8 * C) + E1 + K2 * K + C, by
    have : 0 < r * (K1 + F + 1000 + 8 * C) + K2 * K + C := by positivity
    linarith, fun P s wf hE hs ha hb => ?_⟩
  have sm := wf.sm
  have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0; have he := sm.he; have h1 := sm.h1; have e2 := sm.e2; have iw2 := sm.iw2
  have U0 : 0 < 1 / P.w := by positivity
  have pr : 0 < r * (K1 + F + 1000 + 8 * C) := by positivity
  have pk : 0 < K2 * K := by positivity
  have g1 : E1 * P.et ≤ 1 := by nlinarith
  have g2 : K2 * K * P.et ≤ 1 := by nlinarith
  have g3 : C * P.et ≤ 1 := by nlinarith
  have w1 := sm.w1
  have iwh : 1 / P.w ≤ P.h ^ 2 := sm.iw.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  have Ch : C * P.h ^ 2 ≤ P.h := by
    calc C * P.h ^ 2 = C * P.h * P.h := by ring
      _ ≤ C * P.et * P.h := by gcongr
      _ ≤ 1 * P.h := by gcongr
      _ = _ := one_mul _
  have eb := wf.eb
  set z := P.x s with hz
  have zx : |z - P.x (s + 1)| ≤ 1 := by
    rw [x_succ, sub_add_cancel_left, abs_neg, abs_of_pos q0]; linarith
  have hz5 : |z - P.x (s + 1)| ≤ 5 / 2 * P.et * P.t := zx.trans (by linarith)
  have hf := H1 P s P.d wf g1 z hz5
  let c : Hc r K := ⟨P, s, P.d, z, wf, hz5.trans (by linarith)⟩
  have Ns : (P.n:ℝ) - s = ((P.n - (s + 1) : ℕ) : ℝ) + 1 := c.Ns
  have N0 : 0 < ((P.n - (s + 1) : ℕ) : ℝ) := c.N0
  have m0 : 0 < ((s + 1 : ℕ) : ℝ) := c.m0
  have iN : 1 / ((P.n - (s + 1) : ℕ) : ℝ) ≤ 2 * (1 / P.w) := c.iN
  have im : 1 / ((s + 1 : ℕ) : ℝ) ≤ 2 * (1 / P.w) := c.im
  have M2 := wf.m2; have N2 := wf.N2
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  obtain ⟨-, wa, wb⟩ := wf.wide z (wf.S.mem_z c.cf.z0)
  -- proportions with error `O(h²)`
  have hs := abs_le.1 hs
  have eMs : ((s + 1 : ℕ) : ℝ) = s + 1 := by push_cast; ring
  have wt := P.wt; have wd := P.wd
  have r0 : (r:ℝ) ≠ 0 := by positivity
  have wa1 : P.w * P.a = (P.w - P.t) / r := by rw [eq_div_iff r0]; linarith
  set M : ℝ := ((s + 1 : ℕ) : ℝ) with hM
  set N' : ℝ := ((P.n - (s + 1) : ℕ) : ℝ) with hN'
  have A1 : |z / M - (1 / r - P.h)| ≤ (C + 8) * P.h ^ 2 := by
    have e : z / M - (1 / r - P.h) = -(1 / r - P.a - P.h) + (P.t * (s + 1 - P.w) / P.w - 1) / r * (1 / M) := by
      have : (P.a:ℝ) = (P.w - P.t) / (r * P.w) := by
        rw [eq_div_iff (by positivity)]; linear_combination (eq_div_iff r0).1 wa1
      rw [hz, Dat.x, this, eMs]; field_simp; ring
    have t1 : |P.t * (s + 1 - P.w) / P.w - 1| ≤ 4 := by
      have x1 : P.t * (s + 1 - P.w) / P.w = P.t / P.w * (s + 1 - P.w) := by ring
      have x2 : (P.t:ℝ) / P.w ≤ 1 := (div_le_one w0).2 wf.tw
      have x3 : (0:ℝ) ≤ P.t / P.w := by positivity
      rw [x1, abs_le]; constructor <;> nlinarith
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 1 / M), abs_of_pos (by positivity : (0:ℝ) < r)]
    have : |P.t * (s + 1 - P.w) / P.w - 1| / r * (1 / M) ≤ 4 / 1 * (2 * (1 / P.w)) := by gcongr; linarith
    linarith
  have B1 : |(P.d - z) / (N' + 1) - (1 / r + P.h)| ≤ (C + 8) * P.h ^ 2 := by
    have e : (P.d - z) / (N' + 1) - (1 / r + P.h) = (P.b - 1 / r - P.h) + (s - P.w) * (P.b - 1 / r) * (1 / (N' + 1)) := by
      have x1 : (P.d:ℝ) - z = (N' + 1) * P.b + (s - P.w) * (P.b - 1 / r) := by
        rw [← Ns, hz, Dat.x]; have : (P.d:ℝ) = (P.w - P.t) / r + (P.n - P.w) * P.b := by rw [← wa1]; exact wd.symm
        rw [this]; ring
      rw [x1]; field_simp; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (N' + 1))]
    have i1 : 1 / (N' + 1) ≤ 2 * (1 / P.w) := (one_div_le_one_div_of_le N0 (by linarith)).trans iN
    have i2 : |P.b - 1 / r| ≤ 1 := by
      have := abs_le.1 (hb.trans Ch); rw [abs_le]; constructor <;> linarith only [this.1, this.2, h1, h0]
    have : |(s:ℝ) - P.w| * |P.b - 1 / r| * (1 / (N' + 1)) ≤ 2 * 1 * (2 * (1 / P.w)) := by gcongr
    linarith
  have h80 : 8 * P.h ^ 2 ≤ P.h := by nlinarith
  set a := z / M with haa
  set b := (P.d - z) / (N' + 1) with hbb
  have ga : |a - 1 / r| ≤ 3 * P.h := by have := abs_le.1 A1; rw [abs_le]; constructor <;> linarith only [this.1, this.2, Ch, h80, h0]
  have gb : |b - 1 / r| ≤ 3 * P.h := by have := abs_le.1 B1; rw [abs_le]; constructor <;> linarith only [this.1, this.2, Ch, h80, h0]
  have rt := ro_two (a := 1 / r) (b := 1 / r) (g := 3 * P.h) q0 q3 (by linarith) (by rw [sub_self, abs_zero]; positivity)
    (by rw [sub_self, abs_zero]; positivity) gb (a' := a)
  have R := c.R0_tail
  have r1 : ro (P.al s) (P.be s) P.d z = (1 - a) * b / (1 - b) := by rw [ro, Dat.al, Dat.be, Ns, ← hM, haa, hbb]; ring_nf
  have R : |P.R0 s P.d z - (1 - a) * b / (1 - b)| ≤ 2 * P.h ^ 2 := by
    rw [← r1]; refine (show _ ≤ _ from R).trans ?_
    gcongr; refine le_trans ?_ iwh
    rw [← one_div]; exact pow_le_of_le_one U0.le (by rw [div_le_one w0]; exact w1) (by norm_num)
  -- `Φ`
  have cq : 1 / (2 * (r:ℝ)) = 1 / r / 2 := by field_simp
  have Kh2 : K2 * (K * P.h) ≤ 1 := by
    calc _ = K2 * K * P.h := by ring
      _ ≤ K2 * K * P.et := by gcongr
      _ ≤ 1 := g2
  have cw : 1 / (r:ℝ) / 2 * P.w ≤ P.w / 2 := by
    have := mul_le_mul_of_nonneg_right (q3.trans (by norm_num : (1:ℝ) / 3 ≤ 1)) w0.le; linarith only [this]
  have kh1 : P.h / 300 ≤ K * P.h := by
    have := mul_le_mul_of_nonneg_right hK h0.le; linarith only [this, h0]
  have fn := (H3 (s + 1) (P.n - (s + 1)) P.d z P.w (1 / r) (K * P.h) w1 (by rw [cq]; exact cw.trans M2) (by rw [cq]; exact cw.trans N2) (by rw [cq]; linarith)
    (by rw [cq]; linarith) wa wb Kh2 (iw2.trans kh1)).2.1
  set Φ := f0 (s + 1) (P.n - (s + 1) : ℕ) P.d z with hΦ
  rw [← hN', ← hM, ← haa, ← hv] at fn
  have bh : |(P.d - z) / N' - b| ≤ 4 * P.h ^ 2 := by
    have e : (P.d - z) / N' - b = b * (1 / N') := by rw [hbb]; field_simp; ring
    have b1 : |b| ≤ 2 := by have := abs_le.1 gb; rw [abs_le]; constructor <;> linarith
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / N')]
    calc _ ≤ 2 * (2 * (1 / P.w)) := by gcongr
      _ ≤ _ := by linarith
  have Φ1 : |Φ - 2 * P.h / v| ≤ F * P.h ^ 2 := by
    have e : Φ - 2 * P.h / v = (Φ - ((P.d - z) / N' - a) / v) + (((P.d - z) / N' - a) - 2 * P.h) * (1 / v) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / v)]
    have x1 : |((P.d - z) / N' - a) - 2 * P.h| ≤ (2 * C + 20) * P.h ^ 2 := by
      have := abs_le.1 A1; have := abs_le.1 B1; have := abs_le.1 bh
      rw [abs_le]; constructor <;> linarith
    have x2 : K2 * ((K * P.h) ^ 2 + 1 / P.w) ≤ K2 * (K ^ 2 + 1) * P.h ^ 2 := by
      calc _ ≤ K2 * ((K * P.h) ^ 2 + P.h ^ 2) := by gcongr
        _ = _ := by ring
    have x3 : |((P.d - z) / N' - a) - 2 * P.h| * (1 / v) ≤ (2 * C + 50) * P.h ^ 2 * (1 / v) := by
      gcongr; exact x1.trans (by gcongr; norm_num)
    rw [hF]; linarith
  -- the equation
  have mv := mvt0 (G := KK P.t (P.W (s + 1) P.d) z) (p := fun x => x + (x / 2 + x ^ 2 / 2) * Φ) (p' := fun x => 1 + (1 / 2 + x) * Φ)
    (fun u hu => c.cf.dKx hu)
    (fun u => by
      refine ((hasDerivAt_id u).fun_add ((((hasDerivAt_id u).div_const 2).fun_add ((hasDerivAt_pow 2 u).div_const 2)).mul_const Φ)).congr_deriv ?_
      norm_num) c.cf.zeros.1 (by norm_num) (fun u hu => H2 c.cf u hu) hf.mem
  have mv : |KK P.t (P.W (s + 1) P.d) z (P.H s P.d z) - (P.H s P.d z + (P.H s P.d z / 2 + P.H s P.d z ^ 2 / 2) * Φ)| ≤ K1 * P.h ^ 2 :=
    mv.trans (mul_le_of_le_one_right (by have : 0 < K1 := by linarith
                                         show 0 ≤ K1 * P.h ^ 2; positivity) hf.mem.2)
  rw [hf.kk] at mv
  set H := P.H s P.d z with hH
  have pH0 := hf.mem.1; have pH1 := hf.mem.2
  have ph : 0 ≤ Φ := (div_nonneg h0.le K0.le).trans (c.cf.S.lo _ c.cf.hz)
  have rt : |(1 - a) * b / (1 - b) - 1 / r - (-(a - 1 / r) * (1 / r) + (b - 1 / r)) / (1 - 1 / r)| ≤ 300 * P.h ^ 2 := by
    have e : (1 - 1 / (r:ℝ)) * (1 / r) / (1 - 1 / r) = 1 / r := by exact mul_div_cancel_left₀ _ (by linarith : 1 - 1 / (r:ℝ) ≠ 0)
    rw [e] at rt; refine rt.trans ?_
    calc _ ≤ 12 * (3 * P.h) * (3 * P.h + 3 * P.h) := by gcongr
      _ = 216 * P.h ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  have m1 : |(-(a - 1 / r) * (1 / r) + (b - 1 / r)) / (1 - 1 / r) - 1 / r * (1 + 1 / r) / 2 * (2 * P.h / v)| ≤ 4 * (C + 8) * P.h ^ 2 := by
    have u0 : 0 < 1 - 1 / (r:ℝ) := by linarith
    have e : (-(a - 1 / r) * (1 / r) + (b - 1 / r)) / (1 - 1 / r) - 1 / r * (1 + 1 / r) / 2 * (2 * P.h / v)
        = (-(a - (1 / r - P.h)) * (1 / r) + (b - (1 / r + P.h))) * (1 / (1 - 1 / r)) := by
      rw [hv]; field_simp; ring
    have u1 : 1 / (1 - 1 / (r:ℝ)) ≤ 2 := by rw [div_le_iff₀ u0]; linarith
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 - 1 / (r:ℝ)))]
    have x1 : |-(a - (1 / r - P.h)) * (1 / r) + (b - (1 / r + P.h))| ≤ (C + 8) * P.h ^ 2 * 1 + (C + 8) * P.h ^ 2 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ B1)
      rw [abs_mul, abs_neg, abs_of_pos q0]; gcongr; linarith
    calc _ ≤ ((C + 8) * P.h ^ 2 * 1 + (C + 8) * P.h ^ 2) * 2 := by gcongr
      _ = _ := by ring
  have m2 : |1 / (r:ℝ) * (1 + 1 / r) / 2 * (Φ - 2 * P.h / v)| ≤ F * P.h ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans Φ1
    have : 1 / (r:ℝ) * (1 + 1 / r) ≤ 1 * 2 := mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
    linarith
  have fin : |(H - 1 / r) * (1 + (1 / 2 + (H + 1 / r) / 2) * Φ)| ≤ (K1 + F + 1000 + 8 * C) * P.h ^ 2 := by
    have e : (H - 1 / r) * (1 + (1 / 2 + (H + 1 / r) / 2) * Φ) = -(P.R0 s P.d z - (H + (H / 2 + H ^ 2 / 2) * Φ))
        + (P.R0 s P.d z - (1 - a) * b / (1 - b)) + ((1 - a) * b / (1 - b) - 1 / r - (-(a - 1 / r) * (1 / r) + (b - 1 / r)) / (1 - 1 / r))
        + ((-(a - 1 / r) * (1 / r) + (b - 1 / r)) / (1 - 1 / r) - 1 / r * (1 + 1 / r) / 2 * (2 * P.h / v))
        - 1 / (r:ℝ) * (1 + 1 / r) / 2 * (Φ - 2 * P.h / v) := by ring
    have h2 : 0 < P.h ^ 2 := by positivity
    have := abs_le.1 mv; have := abs_le.1 R; have := abs_le.1 rt; have := abs_le.1 m1; have := abs_le.1 m2
    have c2 : 0 < C * P.h ^ 2 := by positivity
    rw [e, abs_le]; constructor <;> linarith
  have fin2 : |H - 1 / r| ≤ (K1 + F + 1000 + 8 * C) * P.h ^ 2 := by
    refine le_trans ?_ fin
    rw [abs_mul]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    have : 0 ≤ (1 / 2 + (H + 1 / r) / 2) * Φ := mul_nonneg (by linarith) ph
    rw [abs_of_nonneg (by linarith)]; linarith
  have eg : P.g s P.d = -(r * (H - 1 / r)) := by rw [Dat.g, ← hz, ← hH]; field_simp; ring
  rw [eg, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < r)]
  calc _ ≤ r * ((K1 + F + 1000 + 8 * C) * P.h ^ 2) := by gcongr
    _ = r * (K1 + F + 1000 + 8 * C) * P.h ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith
end Corner
