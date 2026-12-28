module

public import FixedProof.Corner.MainCal

@[expose] public section

/-! Radii: existence, uniqueness, growth of `F`. Positivity of the atoms at the lower ranks. -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C : ℝ} {P : Dat r}

/-- the two sets of facts, with `δ` small against `C` -/
structure Env (δ C : ℝ) (P : Dat r) : Prop where
  N : Nice δ P
  K : Cal C P
  hd : 1000 * r * C * δ ≤ 1

namespace Env
variable (E : Env δ C P)
include E

theorem C0 : 0 < C := by linarith [E.K.C1]

theorem Cd : C * δ ≤ 1 / 3000 := by
  have h1 := E.hd; have hr := P.r3'
  have h0 : 0 < C * δ := mul_pos E.C0 E.N.d0
  have : 3 * (C * δ) ≤ r * (C * δ) := by gcongr
  linarith

theorem rCd : r * (C * δ) ≤ 1 / 1000 := by linarith [E.hd]

theorem Ce : C * P.et ≤ C * δ := mul_le_mul_of_nonneg_left E.N.et1 E.C0.le
theorem Ce' : C * P.et ≤ 1 / 3000 := E.Ce.trans E.Cd

theorem Cchi : C * P.chi ≤ C * δ := by
  refine mul_le_mul_of_nonneg_left ?_ E.C0.le
  have h1 := E.N.chi_le 1 (by norm_num)
  have h2 := E.N.inv_w'
  rw [pow_one, ← one_div] at h1
  have := E.N.d0
  have h3 : δ * P.h ≤ δ * 1 := by gcongr; linarith [E.N.hle, E.N.d1]
  linarith

theorem ett : 100 ≤ P.et * P.t := by
  have h1 := E.N.et_t
  have h2 := E.N.d1
  have h3 : 0 < P.et * P.t := mul_pos E.N.et0 P.t0
  have := mul_le_mul_of_nonneg_right h2 h3.le
  linarith

theorem etw : 100 ≤ P.et * P.w := E.ett.trans (mul_le_mul_of_nonneg_left E.N.tw E.N.et0.le)

theorem Fpos {m : ℕ} {D z : ℝ} (hw : P.Win m D) (hz : P.Rk m z) : 0 < P.F m D z := by
  have h1 := E.K.Wpos hw hz
  have h2 := (abs_le.mp (E.K.LF hw hz)).1
  have h3 : 0 < P.L * P.F m D z / P.W m D z := by linarith [E.Ce']
  have h4 : 0 < P.L * P.F m D z := by
    by_contra h; push Not at h
    have := div_nonpos_of_nonpos_of_nonneg h h1.le
    linarith
  exact pos_of_mul_pos_right h4 E.N.L0.le

/-- `W ≈ L F` -/
theorem W_LF {m : ℕ} {D z : ℝ} (hw : P.Win m D) (hz : P.Rk m z) :
    P.W m D z ≤ 1.01 * (P.L * P.F m D z) ∧ P.L * P.F m D z ≤ 1.01 * P.W m D z := by
  have h1 := E.K.Wpos hw hz
  obtain ⟨h2, h3⟩ := abs_le.mp ((E.K.LF hw hz).trans E.Ce')
  rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ h1] at h2
  rw [sub_le_iff_le_add, div_le_iff₀ h1] at h3
  constructor <;> linarith

/-- the logarithmic derivative of `F` -/
theorem dlog {m : ℕ} {D z : ℝ} (hw : P.Win m D) (hz : P.Rk m z) :
    ∃ φ, HasDerivAt (fun y => Real.log (P.F m D y)) φ z ∧ |φ - P.L| ≤ 3 * (C * P.et) * P.L := by
  obtain ⟨h1, h2⟩ := E.K.Fd hw hz
  have h3 := E.K.LF hw hz
  have hW := E.K.Wpos hw hz
  have hF := E.Fpos hw hz
  have hL := E.N.L0
  refine ⟨_, h1.hasDerivAt.log hF.ne', ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, p = deriv (P.F m D) z / P.W m D z := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = P.L * P.F m D z / P.W m D z := ⟨_, rfl⟩
  rw [← hp] at h2; rw [← hq] at h3
  have hq0 : 0 < q := by rw [hq]; positivity
  have e : deriv (P.F m D) z / P.F m D z - P.L = P.L * ((p - q) / q) := by rw [hp, hq]; field_simp
  have hc := E.Ce'
  obtain ⟨p1, p2⟩ := abs_le.mp h2
  obtain ⟨q1, q2⟩ := abs_le.mp h3
  rw [e, abs_mul, abs_of_pos hL, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hL.le
  rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
  have hc0 : 0 ≤ C * P.et := (abs_nonneg _).trans h2
  have : 3 * (C * P.et) * (2 / 3) ≤ 3 * (C * P.et) * q := by gcongr; linarith
  rw [abs_le]; constructor <;> linarith

theorem log_growth {m : ℕ} {D z z' : ℝ} (hw : P.Win m D) (hz : P.Rk m z) (hz' : P.Rk m z') (h : z ≤ z') :
    (1 - 3 * (C * P.et)) * P.L * (z' - z) ≤ Real.log (P.F m D z') - Real.log (P.F m D z) ∧
    Real.log (P.F m D z') - Real.log (P.F m D z) ≤ (1 + 3 * (C * P.et)) * P.L * (z' - z) := by
  have hc : Convex ℝ (Set.Icc z z') := convex_Icc _ _
  have hR : ∀ y ∈ Set.Icc z z', P.Rk m y := fun y hy => by
    have h1 := abs_le.mp hz; have h2 := abs_le.mp hz'
    exact abs_le.mpr ⟨by linarith [hy.1, h1.1], by linarith [hy.2, h2.2]⟩
  have hd : ∀ y ∈ Set.Icc z z', DifferentiableAt ℝ (fun y => Real.log (P.F m D y)) y := fun y hy =>
    (E.dlog hw (hR y hy)).choose_spec.1.differentiableAt
  have hb : ∀ y ∈ Set.Icc z z', |deriv (fun y => Real.log (P.F m D y)) y - P.L| ≤ 3 * (C * P.et) * P.L := fun y hy => by
    obtain ⟨φ, h1, h2⟩ := E.dlog hw (hR y hy)
    rwa [h1.deriv]
  have hco : ContinuousOn (fun y => Real.log (P.F m D y)) (Set.Icc z z') := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hdi : DifferentiableOn ℝ (fun y => Real.log (P.F m D y)) (interior (Set.Icc z z')) := fun y hy =>
    (hd y (interior_subset hy)).differentiableWithinAt
  constructor
  · refine hc.mul_sub_le_image_sub_of_le_deriv hco hdi (fun y hy => ?_) z (Set.left_mem_Icc.mpr h) z' (Set.right_mem_Icc.mpr h) h
    linarith [(abs_le.mp (hb y (interior_subset hy))).1]
  · refine hc.image_sub_le_mul_sub_of_deriv_le hco hdi (fun y hy => ?_) z (Set.left_mem_Icc.mpr h) z' (Set.right_mem_Icc.mpr h) h
    linarith [(abs_le.mp (hb y (interior_subset hy))).2]

/-- crude form -/
theorem growth {m : ℕ} {D z z' : ℝ} (hw : P.Win m D) (hz : P.Rk m z) (hz' : P.Rk m z') (h : z ≤ z') :
    P.F m D z * Real.exp (P.L / 2 * (z' - z)) ≤ P.F m D z' ∧ P.F m D z' ≤ P.F m D z * Real.exp (2 * P.L * (z' - z)) := by
  obtain ⟨h1, h2⟩ := E.log_growth hw hz hz' h
  have f1 := E.Fpos hw hz
  have f2 := E.Fpos hw hz'
  have hc := E.Ce'
  have hc0 : 0 ≤ C * P.et := mul_nonneg E.C0.le E.N.et0.le
  have hL : 0 ≤ P.L * (z' - z) := mul_nonneg E.N.L0.le (by linarith)
  have h3 := mul_le_mul_of_nonneg_right hc hL
  constructor
  · rw [← Real.log_le_log_iff (by positivity) f2, Real.log_mul f1.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  · rw [← Real.log_le_log_iff f2 (by positivity), Real.log_mul f1.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith

omit E in
theorem _root_.Corner.Dat.Rk.icc {m : ℕ} {z : ℝ} (N : Nice δ P) (h : P.Rk m z) :
    z ∈ Set.Icc (P.x m - 3 * P.et * P.t) (P.x m + 3 * P.et * P.t) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have : 0 ≤ P.et * P.t := mul_nonneg N.et0.le P.t0.le
  constructor <;> linarith

theorem F_lt {m : ℕ} {D z z' : ℝ} (hw : P.Win m D) (hz : P.Rk m z) (hz' : P.Rk m z') (h : z < z') :
    P.F m D z < P.F m D z' := E.K.mono hw (hz.icc E.N) (hz'.icc E.N) h

theorem F_le {m : ℕ} {D z z' : ℝ} (hw : P.Win m D) (hz : P.Rk m z) (hz' : P.Rk m z') (h : z ≤ z') :
    P.F m D z ≤ P.F m D z' := h.eq_or_lt.elim (fun h => by rw [h]) fun h => (E.F_lt hw hz hz' h).le

theorem F_le_iff {m : ℕ} {D z z' : ℝ} (hw : P.Win m D) (hz : P.Rk m z) (hz' : P.Rk m z') :
    P.F m D z ≤ P.F m D z' ↔ z ≤ z' :=
  ⟨fun h => by by_contra hc; push Not at hc; exact absurd (E.F_lt hw hz' hz hc) (not_lt.mpr h), E.F_le hw hz hz'⟩

/-- uniqueness of the radius -/
theorem rad_eq {m : ℕ} {D z M : ℝ} (hw : P.Win m D) (hz : P.Rk m z) (h : P.F m D z = M) : P.rad m D M = z := by
  have hz3 := hz.icc E.N
  have he : ∃ z, |z - P.x m| ≤ 3 * P.et * P.t ∧ P.F m D z = M := ⟨z, by
    rw [abs_le]; constructor <;> linarith [hz3.1, hz3.2], h⟩
  unfold Dat.rad
  rw [dite_eq_left he]
  obtain ⟨h1, h2⟩ := he.choose_spec
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  exact (E.K.mono hw).injOn ⟨by linarith, by linarith⟩ hz3 (h2.trans h.symm)

omit E in
theorem _root_.Corner.Dat.F_rad {m : ℕ} {D M : ℝ} (h : |P.rad m D M - P.x m| ≤ 4 * P.et * P.t) :
    P.F m D (P.rad m D M) = M := by
  unfold Dat.rad at h ⊢
  split
  · rename_i he; exact he.choose_spec.2
  · rename_i he
    rw [dite_eq_right he] at h
    have := (abs_le.mp h).2
    linarith

theorem F_cont {m : ℕ} {D z z' : ℝ} (hw : P.Win m D) (hz : P.Rk m z) (hz' : P.Rk m z') : ContinuousOn (P.F m D) (Set.Icc z z') := by
  intro y hy
  have h1 := abs_le.mp hz; have h2 := abs_le.mp hz'
  exact (E.K.Fd hw (abs_le.mpr ⟨by linarith [hy.1, h1.1], by linarith [hy.2, h2.2]⟩)).1.continuousAt.continuousWithinAt

/-- existence of the radius from two bounds -/
theorem rad_between {m : ℕ} {D z z' M : ℝ} (hw : P.Win m D) (hz : P.Rk m z) (hz' : P.Rk m z') (h1 : P.F m D z ≤ M)
    (h2 : M ≤ P.F m D z') : z ≤ P.rad m D M ∧ P.rad m D M ≤ z' ∧ P.F m D (P.rad m D M) = M := by
  have hzz : z ≤ z' := (E.F_le_iff hw hz hz').mp (h1.trans h2)
  obtain ⟨y, hy, hM⟩ := intermediate_value_Icc hzz (E.F_cont hw hz hz') ⟨h1, h2⟩
  have q1 := abs_le.mp hz; have q2 := abs_le.mp hz'
  have hR : P.Rk m y := abs_le.mpr ⟨by linarith [hy.1, q1.1], by linarith [hy.2, q2.2]⟩
  rw [E.rad_eq hw hR hM]
  exact ⟨hy.1, hy.2, hM⟩

/-- the width stays inside `[n]` with room, `D` is at most `3/4` of the rest -/
theorem room {s : ℕ} {D : ℝ} (hw : P.Win s D) : (s : ℝ) + 1 < P.n ∧ 0 < D ∧ 0 < (P.n : ℝ) - s ∧ D ≤ 3 / 4 * (P.n - s) := by
  obtain ⟨h1, h2, h3⟩ := hw
  obtain ⟨h4, h5⟩ := abs_le.mp h1
  have N := E.N
  have d1 := N.d1; have d0 := N.d0
  have e1 := N.et1
  have w0 := N.w0
  have n0 := P.n0
  have hw' : P.et * P.w ≤ 1 / 100 * P.w := by gcongr; linarith
  have w100 := N.w100
  have hwn : P.w ≤ 0.51 * P.n := N.wn.trans (by gcongr; linarith)
  have hd0 : (0:ℝ) < P.d := by have := P.d1; exact_mod_cast this
  have ht : P.et * P.t ≤ 1 / 100 * P.w := (mul_le_mul_of_nonneg_left N.tw N.et0.le).trans hw'
  -- `d ≤ 0.35 n`
  have hr := P.r3'
  have hr0 := P.r0
  have h6 : (P.d : ℝ) ≤ 0.343 * P.n := by
    have hq : 1 / (r:ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr
    have hb : P.b ≤ 0.343 := by
      have dd := E.Cd
      have dd' : 1 * δ ≤ C * δ := mul_le_mul_of_nonneg_right E.K.C1 d0.le
      have h1 := N.b2
      have h2 : (1 + δ) * P.h ≤ 1.01 * 0.001 := by
        have := N.hle
        exact mul_le_mul (by linarith) (by linarith) N.h0.le (by norm_num)
      linarith
    have ha : P.a ≤ 0.343 := by have := N.a1; have : 0 < (1 - δ) * P.h := mul_pos (by linarith) N.h0; linarith
    have := P.wd
    have h7 : P.w * P.a ≤ P.w * 0.343 := by gcongr
    have h8 : (P.n - P.w) * P.b ≤ (P.n - P.w) * 0.343 := mul_le_mul_of_nonneg_left hb (by linarith)
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

omit E in
theorem _root_.Corner.gb_pos_main {N : ℕ} {y : ℝ} (h0 : -1 < y) (h1 : y < N + 1) : 0 < gb N y := by
  unfold gb
  have := Real.Gamma_pos_of_pos (show (0:ℝ) < N + 1 by positivity)
  have := Real.Gamma_pos_of_pos (show (0:ℝ) < y + 1 by linarith)
  have := Real.Gamma_pos_of_pos (show (0:ℝ) < N - y + 1 by linarith)
  positivity

theorem x_le {s : ℕ} {D : ℝ} (hw : P.Win s D) : P.x s + 2 * P.et * P.t + 3 ≤ 0.7 * D ∧ 10 ≤ P.x s - 3 * P.et * P.t ∧
    P.x s + 3 * P.et * P.t + 3 ≤ s := by
  obtain ⟨h1, h2, h3⟩ := hw
  obtain ⟨h4, h5⟩ := abs_le.mp h1
  have N := E.N
  have d1 := N.d1; have d0 := N.d0
  have e1 := N.et1
  have w0 := N.w0
  have w100 := N.w100
  have hr := P.r3'
  have hr0 := P.r0
  have n0 := P.n0
  have hh := N.h0
  have hle : P.h ≤ 0.01 := N.hle.trans (by linarith)
  -- everything in units of `w / r`
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = P.w / r := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; positivity
  have ey : r * y = P.w := by rw [hy]; field_simp
  have htr : P.t / r ≤ 1.01 * (P.w * P.h) := N.t3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  -- `r h ≤ 0.02`, from `r h n = u + 2 t`? not needed: `t / r ≤ w / r`
  have ty : P.t / r ≤ y := by rw [hy]; gcongr; exact N.tw
  have rd : r * δ ≤ 1 / 1000 := by
    have := E.rCd
    have h1 : r * (1 * δ) ≤ r * (C * δ) := by gcongr; exact E.K.C1
    linarith
  have hrh : r * P.h ≤ 0.001 := by
    have : r * P.h ≤ r * δ := by gcongr; exact N.hle
    linarith
  have tr0 : 0 ≤ P.t / (r:ℝ) := by have := P.t0; positivity
  have ty2 : P.t / r ≤ 0.002 * y := by
    have : P.w * P.h = y * (r * P.h) := by rw [← ey]; ring
    rw [this] at htr
    have : y * (r * P.h) ≤ y * 0.001 := by gcongr
    linarith
  have ett : P.et * P.t ≤ 0.002 * y := by
    have e : P.et * P.t = (r * P.et) * (P.t / r) := by field_simp
    have h6 : r * P.et ≤ 1 := by
      have : r * P.et ≤ r * δ := by gcongr
      linarith
    rw [e]
    have : 0 ≤ P.t / (r:ℝ) := by have := P.t0; positivity
    have := mul_le_mul_of_nonneg_right h6 this
    linarith
  have ew : P.et * P.w ≤ 0.001 * y * 1 := by
    have e : P.et * P.w = (r * P.et) * y := by rw [← ey]; ring
    have : r * P.et ≤ r * δ := by gcongr
    rw [e]
    calc _ ≤ 0.001 * y := by gcongr; linarith
      _ = _ := by ring
  have yb : 1000 ≤ y := by have := E.etw; linarith
  have hx : P.x s = s / r - P.t / r := by unfold Dat.x; ring
  have hs1 : (s:ℝ) / r ≤ y + 0.002 * y := by
    rw [div_le_iff₀ hr0]
    have : 2 * (P.et * P.w) ≤ 0.002 * y * r := by nlinarith
    linarith
  have hs2 : y - 0.002 * y ≤ (s:ℝ) / r := by
    rw [le_div_iff₀ hr0]
    have : 2 * (P.et * P.w) ≤ 0.002 * y * r := by nlinarith
    linarith
  -- `d ≥ n / r ≥ w / (0.51 r)`
  have hd : 1.9 * y ≤ P.d := by
    have h7 : P.w ≤ 0.51 * P.n := N.wn.trans (by gcongr; linarith)
    have h8 : (P.n : ℝ) ≤ r * P.d := by exact_mod_cast P.hu
    have : r * (1.9 * y) ≤ r * P.d := by linarith
    exact le_of_mul_le_mul_left this hr0
  have hs3 : 2.9 * y ≤ s := by
    have : 3 * y ≤ r * y := by gcongr
    linarith
  rw [hx]
  refine ⟨by linarith, by linarith, by linarith⟩

theorem Wlow {s : ℕ} {D z : ℝ} (hw : P.Win s D) (h0 : 0 ≤ z) (h1 : z ≤ P.x s + 2 * P.et * P.t + 3) : 0 < P.W s D z := by
  obtain ⟨a1, a2, a3, a4⟩ := E.room hw
  obtain ⟨b1, b2, b3⟩ := E.x_le hw
  have : 0 ≤ P.et * P.t := mul_nonneg E.N.et0.le P.t0.le
  have hsn : s ≤ P.n := by
    have : (s:ℝ) ≤ P.n := by linarith
    exact_mod_cast this
  exact mul_pos (gb_pos_main (by linarith) (by linarith)) (gb_pos_main (by linarith) (by rw [Nat.cast_sub hsn]; linarith))

end Env
end Corner
