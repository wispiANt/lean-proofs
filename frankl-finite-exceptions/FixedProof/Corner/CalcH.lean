module

public import FixedProof.Corner.CalcRad

@[expose] public section

/-! The increment `P.H s D` of the radius is twice differentiable, with the values of `Sol`. -/
open Finset Filter Topology
namespace Corner

section
variable {r : ℕ} (P : Dat r) (s : ℕ) (D : ℝ)
/-- `Φ`, `Φ₁` at width `s + 1` -/
noncomputable def Dat.ph (y : ℝ) : ℝ := f0 (s + 1) (P.n - (s + 1) : ℕ) D y
noncomputable def Dat.ph1 (y : ℝ) : ℝ := f1 (s + 1) (P.n - (s + 1) : ℕ) D y
noncomputable def Dat.al (_ : Dat r) (s : ℕ) : ℝ := 1 / ((s + 1 : ℕ) : ℝ)
noncomputable def Dat.be (P : Dat r) (s : ℕ) : ℝ := 1 / ((P.n : ℝ) - s)
noncomputable def Dat.be' (P : Dat r) (s : ℕ) : ℝ := 1 / ((P.n - (s + 1) : ℕ) : ℝ)
noncomputable def Dat.R0 (y : ℝ) : ℝ := Rs P.t (P.W (s + 1) D) (P.al s) (P.be s) D y
noncomputable def Dat.R1 (y : ℝ) : ℝ := Rs1 P.t (P.W (s + 1) D) (P.ph s D) (P.al s) (P.be s) D y
noncomputable def Dat.R2 (y : ℝ) : ℝ := Rs2 P.t (P.W (s + 1) D) (P.ph s D) (P.ph1 s D) (P.al s) (P.be s) D y
/-- `H'` -/
noncomputable def Dat.Hd (y : ℝ) : ℝ := (P.R1 s D y + pf P.t (P.W (s + 1) D) (P.ph s D) y + P.ph s D y * P.R0 s D y)
  / kap P.t (P.W (s + 1) D) (P.ph s D) y (P.H s D y) - 1
/-- `H''` -/
noncomputable def Dat.Hdd (y : ℝ) : ℝ := (P.R2 s D y + pf1 P.t (P.W (s + 1) D) (P.ph s D) (P.ph1 s D) y
  + P.ph1 s D y * P.R0 s D y + P.ph s D y * P.R1 s D y
  - (1 + P.Hd s D y) * ((1 + P.Hd s D y) * kapx P.t (P.W (s + 1) D) (P.ph s D) (P.ph1 s D) y (P.H s D y)
    - P.ph s D y * kap P.t (P.W (s + 1) D) (P.ph s D) y (P.H s D y))) / kap P.t (P.W (s + 1) D) (P.ph s D) y (P.H s D y)
end

structure HF {r : ℕ} (E : ℝ) (P : Dat r) (s : ℕ) (D z : ℝ) : Prop where
  mem : P.H s D z ∈ Set.Icc (0:ℝ) 1
  eq : P.F (s + 1) D (z + P.H s D z) = P.F s D z
  kk : KK P.t (P.W (s + 1) D) z (P.H s D z) = P.R0 s D z
  near : |P.H s D z - 1 / r| ≤ E * (P.et * P.h)
  near1 : |P.Hd s D z - (P.al s - P.be' s) / 2| ≤ E * (P.et * (1 / P.w))
  near2 : |P.Hdd s D z + (1 - 2 * (1 / r)) * (P.al s + P.be' s) ^ 2 / (6 * (1 / r * (1 - 1 / r)))| ≤ E * (P.et * (1 / P.w ^ 2))
  kap0 : 1 / 2 ≤ kap P.t (P.W (s + 1) D) (P.ph s D) z (P.H s D z)

theorem H_near (r : ℕ) (K : ℝ) (hK : 1 ≤ K) : ∃ E : ℝ, 1 ≤ E ∧ ∀ (P : Dat r) (s : ℕ) (D : ℝ), WF K P (s + 1) D → E * P.et ≤ 1 →
    ∀ z, |z - P.x (s + 1)| ≤ 5 / 2 * P.et * P.t → HF E P s D z := by
  obtain ⟨E1, hE1, H1⟩ := Hc.H_ex r K hK
  obtain ⟨E2, hE2, H2⟩ := Hc.Rs_near r K hK
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, le_rfl, fun P => absurd P.r3 hr⟩
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨E, e1, e2, e3⟩ : ∃ E : ℝ, 1 ≤ E ∧ E2 ≤ E ∧ (r:ℝ) + 2 ≤ E := ⟨1 + E2 + (r + 2), by linarith, by linarith, by linarith⟩
  obtain ⟨E3, hE3, H3⟩ := Sol.main K E hK e1
  have K0 : 0 < K := by linarith
  refine ⟨(E1 + E3) * K, by nlinarith, fun P s D wf hE z hz => ?_⟩
  have et0 := wf.e0
  have ek : 0 < K * P.et := by positivity
  let c : Hc r K := ⟨P, s, D, z, wf, hz.trans (by linarith [wf.et0])⟩
  have g1 : E1 * (K * P.et) ≤ 1 := by nlinarith
  have g3 : E3 * (K * P.et) ≤ 1 := by nlinarith
  obtain ⟨a1, a2, a3⟩ := H1 c g1 hz
  obtain ⟨b1, b2, b3⟩ := H2 c
  have w0 : 0 < P.w := c.w0
  have h0 : 0 < P.h := c.h0
  have hz6 := c.hz6 (y := z) (by show |z - z| ≤ 2; simp)
  have le : ∀ {x y : ℝ}, 0 ≤ y → x ≤ E2 * y → x ≤ E * y := fun hy hx => hx.trans (mul_le_mul_of_nonneg_right e2 hy)
  have le1 : ∀ {y : ℝ}, 0 ≤ y → y ≤ E * y := fun hy => le_mul_of_one_le_left hy e1
  let S : Sol K E :=
    { c.cf with
      q := 1 / r, α := P.al s, β := P.be' s, R := P.R0 s D z, R1 := P.R1 s D z, R2 := P.R2 s D z, H := P.H s D z
      q0 := one_div_le_one_div_of_le (by linarith) (by linarith)
      q1 := one_div_le_one_div_of_le (by norm_num) r3
      a0 := c.al0.le
      a1 := c.im.trans ((mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ E) (one_div_pos.2 w0).le).trans (le_of_eq (mul_one_div _ _)))
      b0 := c.be'0.le
      b1 := c.iN.trans ((mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ E) (one_div_pos.2 w0).le).trans (le_of_eq (mul_one_div _ _)))
      nA := le (mul_pos c.cf.e0 h0).le b1
      nA1 := le (mul_pos c.cf.e0 (one_div_pos.2 w0)).le b2
      nA2 := le (mul_pos c.cf.e0 (one_div_pos.2 (pow_pos w0 2))).le b3
      nF1 := le_trans (by have := wf.v1 z hz6; exact this) (by
        refine le_trans (le_of_eq ?_) (le1 (mul_nonneg ek.le (one_div_pos.2 w0).le))
        show K * (P.et * (1 / P.w)) = K * P.et * (1 / P.w); ring)
      nF2 := le_trans (by have := wf.v2 z hz6; exact this) (by
        refine le_trans (le_of_eq ?_) (le1 (mul_nonneg ek.le (one_div_pos.2 (pow_pos w0 2)).le))
        show K * (P.et * (1 / P.w ^ 2)) = K * P.et * (1 / P.w ^ 2); ring)
      Hm := a1
      eq := a3 }
  obtain ⟨d1, d2, d3, d4⟩ := H3 S g3
  have up : ∀ {x y : ℝ}, 0 ≤ y → x ≤ E3 * (K * P.et * y) → x ≤ (E1 + E3) * K * (P.et * y) := fun {x y} hy hx => by
    refine hx.trans ?_
    have : 0 ≤ E1 * (K * P.et * y) := by positivity
    nlinarith
  exact ⟨a1, a2, a3, up h0.le d2, up (by positivity) d3, up (by positivity) d4, d1⟩

section
variable {r : ℕ} {K E : ℝ} {P : Dat r} {s : ℕ} {D : ℝ}

theorem near_ev {z c a : ℝ} (hz : |z - c| < a) : ∀ᶠ y in 𝓝 z, |y - c| < a :=
  (continuous_id.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const hz

theorem dHs (hK : 1 ≤ K) (wf : WF K P (s + 1) D) (hf : ∀ z, |z - P.x (s + 1)| ≤ 5 / 2 * P.et * P.t → HF E P s D z) {z : ℝ}
    (hz : |z - P.x (s + 1)| < 5 / 2 * P.et * P.t) :
    HasDerivAt (P.H s D) (P.Hd s D z) z ∧ HasDerivAt (P.Hd s D) (P.Hdd s D z) z := by
  have e0 := wf.et0
  have eb := wf.eb
  let c : ∀ y, |y - P.x (s + 1)| < 5 / 2 * P.et * P.t → Hc r K := fun y hy => ⟨P, s, D, y, wf, hy.le.trans (by linarith)⟩
  have ev := near_ev hz
  set cz := c z hz with hc
  have m1 := cz.cf.z0
  have mz := cz.cf.hz
  have h := hf z hz.le
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  have o1 := cz.ob (y := z) (by show z - _ ≤ z; linarith) (by show z ≤ z + 2; linarith)
  have o2 := cz.ob (y := z - (P.t + 1 : ℕ)) (by show z - _ ≤ _; push_cast; exact le_of_eq (by ring) |>.trans (by linarith : z - (P.t + 2) ≤ z - (P.t + 1)))
    (by show _ ≤ z + 2; push_cast; linarith)
  obtain ⟨dR0, dR1⟩ := dRs wf.S (α := P.al s) (β := P.be s) (D := D) m1 (ne_of_gt (lt_of_lt_of_le (by norm_num) o1))
    (ne_of_gt (lt_of_lt_of_le (by norm_num) o2))
  have dR0 : HasDerivAt (P.R0 s D) (P.R1 s D z) z := dR0
  have dR1 : HasDerivAt (P.R1 s D) (P.R2 s D z) z := dR1
  have dW : HasDerivAt (P.W (s + 1) D) (P.ph s D z * P.W (s + 1) D z) z := wf.S.dW _ mz
  have dph : HasDerivAt (P.ph s D) (P.ph1 s D z) z := wf.S.d1 _ mz
  have dp : HasDerivAt (pf P.t (P.W (s + 1) D) (P.ph s D)) (pf1 P.t (P.W (s + 1) D) (P.ph s D) (P.ph1 s D) z) z := wf.S.dpf m1
  have Wp : 0 < P.W (s + 1) D z := wf.S.pos _ mz
  have z6 : |z - P.x (s + 1)| ≤ 6 * P.et * P.t := hz.le.trans (by linarith)
  have zH : |z + P.H s D z - P.x (s + 1)| < 3 * P.et * P.t := by
    have e : z + P.H s D z - P.x (s + 1) = (z - P.x (s + 1)) + P.H s D z := by ring
    rw [e]; refine (abs_add_le _ _).trans_lt ?_
    rw [abs_of_nonneg h.mem.1]; linarith [h.mem.2]
  have zH6 : |z + P.H s D z - P.x (s + 1)| ≤ 6 * P.et * P.t := zH.le.trans (by linarith)
  have mH := wf.mem _ zH6
  have mH' := wf.S.mem_z mH
  have WH : 0 < P.W (s + 1) D (z + P.H s D z) := wf.S.pos _ mH'
  have pH := wf.S.pf_pos mH
  have pH : 0 < pf P.t (P.W (s + 1) D) (P.ph s D) (z + P.H s D z) := pH
  -- derivative of `F_s`
  have dFs : HasDerivAt (P.F s D) ((pf P.t (P.W (s + 1) D) (P.ph s D) z * P.W (s + 1) D z)
      + (P.R1 s D z * P.W (s + 1) D z + P.R0 s D z * (P.ph s D z * P.W (s + 1) D z))) z := by
    refine ((wf.dF z6).fun_add (dR0.fun_mul dW)).congr_of_eventuallyEq ?_
    filter_upwards [ev] with y hy using (c y hy).Fs_eq
  have dr := wf.drad zH
  rw [h.eq] at dr
  have d1 : HasDerivAt (P.H s D) (P.Hd s D z) z := by
    have := (dr.comp z dFs).fun_sub (hasDerivAt_id z)
    refine (this.congr_deriv ?_)
    have q1 : pf P.t (P.W (s + 1) D) (f0 (s + 1) (P.n - (s + 1) : ℕ) D) (z + P.H s D z) ≠ 0 := pH.ne'
    have q2 := WH.ne'
    have q3 := Wp.ne'
    have q4 : pf P.t (P.W (s + 1) D) (P.ph s D) (z + P.H s D z) ≠ 0 := pH.ne'
    have e : pf P.t (P.W (s + 1) D) (f0 (s + 1) (P.n - (s + 1) : ℕ) D) (z + P.H s D z) = pf P.t (P.W (s + 1) D) (P.ph s D) (z + P.H s D z) := rfl
    rw [Dat.Hd, kap, e]
    field_simp
    ring
  refine ⟨d1, ?_⟩
  have dg : HasDerivAt (fun y => y + P.H s D y) (1 + P.Hd s D z) z := (hasDerivAt_id z).fun_add d1
  have dpg : HasDerivAt (fun y => pf P.t (P.W (s + 1) D) (P.ph s D) (y + P.H s D y))
      (pf1 P.t (P.W (s + 1) D) (P.ph s D) (P.ph1 s D) (z + P.H s D z) * (1 + P.Hd s D z)) z :=
    HasDerivAt.comp (h₂ := pf P.t (P.W (s + 1) D) (P.ph s D)) z (wf.S.dpf mH) dg
  have dWg : HasDerivAt (fun y => P.W (s + 1) D (y + P.H s D y))
      (P.ph s D (z + P.H s D z) * P.W (s + 1) D (z + P.H s D z) * (1 + P.Hd s D z)) z :=
    HasDerivAt.comp (h₂ := P.W (s + 1) D) z (wf.S.dW _ mH') dg
  have dk : HasDerivAt (fun y => kap P.t (P.W (s + 1) D) (P.ph s D) y (P.H s D y))
      ((1 + P.Hd s D z) * kapx P.t (P.W (s + 1) D) (P.ph s D) (P.ph1 s D) z (P.H s D z)
        - P.ph s D z * kap P.t (P.W (s + 1) D) (P.ph s D) z (P.H s D z)) z := by
    refine (dpg.fun_mul (dWg.fun_div dW Wp.ne')).congr_deriv ?_
    rw [kapx, kap]; have q3 := Wp.ne'; field_simp; ring
  have k0 : kap P.t (P.W (s + 1) D) (P.ph s D) z (P.H s D z) ≠ 0 := by linarith [h.kap0]
  refine ((((dR1.fun_add dp).fun_add (dph.fun_mul dR0)).fun_div dk k0).sub_const 1).congr_deriv ?_
  have e : P.R1 s D z + pf P.t (P.W (s + 1) D) (P.ph s D) z + P.ph s D z * P.R0 s D z
      = (1 + P.Hd s D z) * kap P.t (P.W (s + 1) D) (P.ph s D) z (P.H s D z) := by
    rw [Dat.Hd]; field_simp; ring
  rw [e, Dat.Hdd]; field_simp; ring
end
end Corner
