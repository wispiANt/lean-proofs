module

public import FixedProof.Corner.MainStep

@[expose] public section

/-! The envelope for a slightly raised parameter `D ≤ d + h`. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C M κ : ℝ} {P : Dat r}

namespace Env
variable (E : Env δ C P)
include E

theorem hept : P.h ≤ P.ep * P.t := by
  have N := E.N
  have h1 : P.sg * P.t ≤ P.ep * P.t := by
    have : P.sg ≤ P.ep := N.see.trans (mul_le_of_le_one_left N.ep0.le (by linarith [N.d1]))
    exact mul_le_mul_of_nonneg_right this P.t0.le
  have h2 := N.st
  have h3 : 0 < P.sg * P.t := mul_pos N.sg0 P.t0
  have := mul_le_mul_of_nonneg_right N.d1 h3.le
  linarith [N.hle, N.d1]

theorem wD {s : ℕ} {D : ℝ} (hw : P.Win s P.d) (h0 : (P.d:ℝ) ≤ D) (h1 : D ≤ P.d + P.h) : P.Win s D :=
  ⟨hw.1, h0, by have := E.ett; have := E.N.hle; have := E.N.d1; linarith⟩

/-- widths close to the turn are in the window -/
theorem win_J {b : ℕ} (hM : (2 * C + 1) * δ ≤ 1) (hb : (b:ℝ) ≤ P.sg * P.w) (s : ℕ) (h1 : P.Jd ≤ s + b) (h2 : s ≤ P.Jd + b) : P.Win s P.d := by
  have hC := E.C0
  refine E.win_M' hM (by linarith) ?_
  obtain ⟨j1, j2⟩ := abs_le.mp E.J_near
  have h1 : (P.Jd : ℝ) ≤ s + b := by exact_mod_cast h1
  have h2 : (s : ℝ) ≤ P.Jd + b := by exact_mod_cast h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `g` below the turn -/
theorem g_tel (hM : (2 * C + 1) * δ ≤ 1) (a : ℕ) (hb : (a:ℝ) + 2 ≤ P.sg * P.w) (haJ : a + 1 ≤ P.Jd) :
    a * (P.h / (C * P.w)) ≤ P.g (P.Jd - 1 - a) P.d ∧ P.g (P.Jd - 1 - a) P.d ≤ (a + 1) * (C * P.h / P.w) := by
  have W : ∀ s, P.Jd ≤ s + (a + 2) → s ≤ P.Jd + (a + 2) → P.Win s P.d := fun s h1 h2 =>
    E.win_J hM (by push_cast; linarith) s h1 h2
  induction a with
  | zero =>
    have W0 := W (P.Jd - 1) (by omega) (by omega)
    have W1 := W P.Jd (by omega) (by omega)
    have h1 := (E.Jfact W0).1.mpr (by omega)
    have h2 : ¬ 0 ≤ P.g P.Jd P.d := fun h => by have := (E.Jfact W1).1.mp h; omega
    have e : P.Jd - 1 + 1 = P.Jd := by omega
    have h3 := (E.K.g1 W0 (by rwa [e])).2
    rw [e] at h3
    push Not at h2
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add, one_mul]
    exact ⟨h1, by linarith⟩
  | succ a ih =>
    push_cast at hb
    obtain ⟨i1, i2⟩ := ih (by linarith) (by omega) fun s h1 h2 => W s (by omega) (by omega)
    have e : P.Jd - 1 - (a + 1) + 1 = P.Jd - 1 - a := by omega
    have h3 := E.K.g1 (W (P.Jd - 1 - (a + 1)) (by omega) (by omega)) (by rw [e]; exact W _ (by omega) (by omega))
    rw [e] at h3
    push_cast
    constructor <;> linarith [h3.1, h3.2]

/-- `g` at the raised parameter -/
theorem g_tel_D (hM : (2 * C + 1) * δ ≤ 1) (a : ℕ) (hb : (a:ℝ) + 2 ≤ P.sg * P.w) (haJ : a + 1 ≤ P.Jd) {D : ℝ} (h0 : (P.d:ℝ) ≤ D)
    (h1 : D ≤ P.d + P.h) : (a / C - C) * (P.h / P.w) ≤ P.g (P.Jd - 1 - a) D := by
  have h2 := (E.g_tel hM a hb haJ).1
  have W0 : P.Win (P.Jd - 1 - a) P.d := E.win_J hM (b := a + 2) (by push_cast; linarith) _ (by omega) (by omega)
  have h3 := (E.K.g2 W0 (E.wD W0 h0 h1) h0).2
  have h4 : C * (D - P.d) / P.w ≤ C * P.h / P.w := by
    have := E.N.w0; have := E.C0; gcongr; linarith
  have e : (a / C - C) * (P.h / P.w) = a * (P.h / (C * P.w)) - C * P.h / P.w := by
    have := E.C0; have := E.N.w0; field_simp
  rw [e]; linarith

/-- the turn moves by a bounded amount -/
theorem J_D (hM : (2 * C + 1) * δ ≤ 1) {A₂ : ℕ} (hA : C ^ 2 ≤ A₂) (hb : (A₂:ℝ) + 2 ≤ P.sg * P.w) {D : ℝ} (h0 : (P.d:ℝ) ≤ D)
    (h1 : D ≤ P.d + P.h) : P.J D ≤ P.Jd ∧ P.Jd ≤ P.J D + A₂ := by
  obtain ⟨j1, j2, j3⟩ := E.K.J1 h0 (by linarith [E.hept])
  refine ⟨j2, ?_⟩
  by_cases hJ : P.Jd ≤ A₂
  · omega
  have h2 := E.g_tel_D hM A₂ hb (by omega) h0 h1
  have h3 : 0 ≤ (A₂ / C - C) * (P.h / P.w) := by
    have := E.C0; have := E.N.w0; have := E.N.h0
    refine mul_nonneg (sub_nonneg.mpr ?_) (by positivity)
    rw [le_div_iff₀ E.C0]; linarith
  have W0 : P.Win (P.Jd - 1 - A₂) P.d := E.win_J hM (b := A₂ + 2) (by push_cast; linarith) _ (by omega) (by omega)
  have := (j3 (E.wD W0 h0 h1)).1.mp (h3.trans h2)
  omega

/-- the envelope at the raised parameter against the ideal radius -/
theorem B_D (hM : (2 * C + 1) * δ ≤ 1) {A₂ : ℕ} (hA : C ^ 2 ≤ A₂) (hb : (A₂:ℝ) + 2 ≤ P.sg * P.w) {D : ℝ} (h0 : (P.d:ℝ) ≤ D)
    (h1 : D ≤ P.d + P.h) {s : ℕ} (hs : 1 ≤ s) (hw : P.Win (s - 1) P.d) :
    0 ≤ P.B s D - P.x s ∧ P.B s D - P.x s ≤ C * P.h * (max 0 ((s:ℝ) - P.Jd) + A₂) ^ 2 / P.w ∧ (s ≤ P.J D → P.B s D = P.x s) := by
  obtain ⟨j1, j2, j3⟩ := E.K.J1 h0 (by linarith [E.hept])
  obtain ⟨-, k2⟩ := E.J_D hM hA hb h0 h1
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hw
  obtain ⟨g1, -, g3⟩ := j3 (E.wD hw h0 h1)
  have hC := E.C0; have hh := E.N.h0; have w0 := E.N.w0
  by_cases hJ : u + 1 ≤ P.J D
  · have e : P.B (u + 1) D = P.x (u + 1) := by
      change (if 0 ≤ P.g u D then P.x (u + 1) else _) = _
      rw [if_pos (g1.mpr hJ)]
    rw [e, sub_self]
    exact ⟨le_rfl, by positivity, fun _ => rfl⟩
  · obtain ⟨-, -, b1, b2⟩ := g3 (by omega)
    refine ⟨b1, b2.trans ?_, fun h => absurd h hJ⟩
    have k3 : (P.Jd : ℝ) ≤ P.J D + A₂ := by exact_mod_cast k2
    have k4 : (P.J D : ℝ) ≤ u + 1 := by exact_mod_cast (by omega : P.J D ≤ u + 1)
    push_cast
    have : (u:ℝ) + 1 - P.J D ≤ max 0 ((u:ℝ) + 1 - P.Jd) + A₂ := by have := le_max_right 0 ((u:ℝ) + 1 - P.Jd); linarith
    gcongr

/-- the recursion of the envelope with its error at the turn -/
theorem B_rec {D : ℝ} (h0 : (P.d:ℝ) ≤ D) (h1 : D ≤ P.d + P.h) {s : ℕ} (hs : 1 ≤ s) (hw' : P.Win (s - 1) P.d) (hw : P.Win s P.d) :
    |P.B (s + 1) D - (P.B s D + P.H s D (P.B s D))| ≤ max 0 (P.g s P.d) := by
  obtain ⟨j1, j2, j3⟩ := E.K.J1 h0 (by linarith [E.hept])
  have g1 := (j3 (E.wD hw h0 h1)).1
  by_cases hg : 0 ≤ P.g s D
  · have e : P.B (s + 1) D = P.x (s + 1) := if_pos hg
    have hsJ := g1.mp hg
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hw'
    have e2 : P.B (u + 1) D = P.x (u + 1) := if_pos ((j3 (E.wD hw' h0 h1)).1.mpr (by omega))
    have g2 := (E.K.g2 hw (E.wD hw h0 h1) h0).1
    have e3 : P.x (u + 1 + 1) - (P.x (u + 1) + P.H (u + 1) D (P.x (u + 1))) = P.g (u + 1) D / r := by
      rw [P.x_succ]; unfold Dat.g; have := P.r0; field_simp; ring
    rw [e, e2, e3, abs_of_nonneg (div_nonneg hg P.r0.le)]
    exact (div_le_self hg (by linarith [P.r3'])).trans ((by linarith : P.g (u + 1) D ≤ _).trans (le_max_right _ _))
  · have e : P.B (s + 1) D = P.B s D + P.H s D (P.B s D) := if_neg hg
    rw [e, sub_self, abs_zero]; exact le_max_left _ _

/-- one step of the distance to the envelope -/
theorem step_B {Cb : ℝ} (hb : BR κ Cb P) (hCb : 2 * C * Cb * δ ≤ 1) (hCb0 : 0 ≤ Cb) {x : Nd r} (hx : P.Ok x) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2)
    (hD1 : x.D ≤ P.d + P.h) (hm : 3 ≤ x.m)
    (hBR : P.Rk (x.m - 1) (P.B (x.m - 1) x.D)) {e τ : ℝ} (hτ : max 0 (P.g (x.m - 1) P.d) ≤ τ) (he : ∀ l, |P.XX x l - P.B x.m x.D| ≤ e) (i l : Fin r) :
    |P.XX (P.child κ x i) l - P.B (x.m - 1) (P.child κ x i).D| ≤ (1 + 2 * C / P.w) * e + 5 * r * P.pp x + 2 * τ + 5 * (C * P.chi) := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by omega⟩
  have hs1 : x.m - 1 = s := by omega
  have hC := E.C0
  have w0 := E.N.w0
  have h0 := E.N.h0
  have hx1 := E.win_pred hx
  have hz := E.rk_z hx l
  have hX := E.X_z hx l
  have hH := E.Hz hx l
  have hc := (E.child_X hx hκ hκ1 i l).1
  have hl := E.ll_mem hx l
  have hee := E.abs_e hx l
  have hel := he l
  have p0 := (E.pp_mem hx).1
  have p2 := E.pp2 hx
  rw [hs1] at hz hX hBR hτ hH ⊢
  rw [hs1] at hx1
  rw [hs] at hel
  have hWd : ∀ s' : ℕ, |(s':ℝ) - P.w| ≤ 2 * P.et * P.w → P.Win s' P.d := fun s' h => E.win_d h
  have hw' : P.Win (s - 1) P.d := by
    refine hWd _ ?_
    rw [Nat.cast_sub (by omega)]
    have h1 := hx.wm
    rw [hs] at h1; push_cast at h1 ⊢
    obtain ⟨h2, h3⟩ := abs_le.mp h1
    have := E.etw
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hw := hWd _ hx1.1
  have hrec := (E.B_rec hx.D0 hD1 (by omega) hw' hw).trans hτ
  have hchi : 0 ≤ C * P.chi := mul_nonneg hC.le E.N.chi0.le
  have hCh : C * P.h ≤ 1 / 3000 := by have := mul_le_mul_of_nonneg_left E.N.hle hC.le; linarith [E.Cd]
  -- the drop against the average
  have hlp : P.ll x l ≤ r * P.pp x := by
    rw [E.pp_eq hx, mul_div_cancel₀ _ P.r0.ne']
    exact single_le_sum (f := fun l => P.ll x l) (fun l _ => (E.ll_mem hx l).1) (mem_univ l)
  -- radius plus increment
  have a1 : |P.XX x l - (P.zz x l + P.H s x.D (P.zz x l))| ≤ P.ll x l + C * P.chi := by
    have b1 : C * P.h * min (P.ll x l) |1 - P.ll x l| ≤ 1 / 2 * P.ll x l := by
      have h1 : 0 ≤ min (P.ll x l) |1 - P.ll x l| := le_min hl.1 (abs_nonneg _)
      calc _ ≤ 1 / 2 * min (P.ll x l) |1 - P.ll x l| := by gcongr; linarith
        _ ≤ _ := by gcongr; exact min_le_left _ _
    have b2 : 0 ≤ P.ll x l * P.H s x.D (P.zz x l) ∧ P.ll x l * P.H s x.D (P.zz x l) ≤ P.ll x l * (1 / 2) :=
      ⟨mul_nonneg hl.1 hH.1, mul_le_mul_of_nonneg_left hH.2 hl.1⟩
    obtain ⟨c1, c2⟩ := abs_le.mp hX
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have a2 := E.K.H2 hx1 hz hBR
  obtain ⟨y, hy⟩ : ∃ y, y = P.zz x l - P.B s x.D := ⟨_, rfl⟩
  rw [← hy] at a2
  have a3 : |y| ≤ e + P.ll x l + C * P.chi + τ + C / P.w * |y| := by
    have b0 : y = (P.XX x l - P.B (s + 1) x.D) - (P.XX x l - (P.zz x l + P.H s x.D (P.zz x l))) +
        (P.B (s + 1) x.D - (P.B s x.D + P.H s x.D (P.B s x.D))) - (P.H s x.D (P.zz x l) - P.H s x.D (P.B s x.D)) := by rw [hy]; ring
    have b1 : C * |y| / P.w = C / P.w * |y| := by ring
    rw [b1] at a2
    obtain ⟨c1, c2⟩ := abs_le.mp a1; obtain ⟨c3, c4⟩ := abs_le.mp a2; obtain ⟨c5, c6⟩ := abs_le.mp hrec
    obtain ⟨c7, c8⟩ := abs_le.mp hel
    have : |y| = |(P.XX x l - P.B (s + 1) x.D) - (P.XX x l - (P.zz x l + P.H s x.D (P.zz x l))) +
        (P.B (s + 1) x.D - (P.B s x.D + P.H s x.D (P.B s x.D))) - (P.H s x.D (P.zz x l) - P.H s x.D (P.B s x.D))| := congrArg abs b0
    rw [this]
    rw [this] at c3 c4
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hCw : C / P.w ≤ 1 / 4 := by
    have h1 := E.N.inv_w'
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    have h3 : C * (δ * P.h) = C * P.h * δ := by ring
    have h4 : C * P.h * δ ≤ 1 / 3000 * 1 := by gcongr; exact E.N.d0.le; linarith [E.N.d1]
    calc C / P.w = C * (1 / P.w) := by ring
      _ ≤ 1 / 4 := by linarith
  have hCw0 : 0 ≤ C / P.w := by positivity
  obtain ⟨q, hq⟩ : ∃ q, q = P.ll x l + C * P.chi + τ := ⟨_, rfl⟩
  have e0 : 0 ≤ e := (abs_nonneg _).trans hel
  have q0 : 0 ≤ q := by rw [hq]; have := (le_max_left _ _).trans hτ; linarith [hl.1]
  have a4 : |y| ≤ (1 + 2 * (C / P.w)) * e + 1.5 * q := by
    have h1 : |y| * (1 - C / P.w) ≤ e + q := by linarith
    have h2 : (e + q) ≤ ((1 + 2 * (C / P.w)) * e + 1.5 * q) * (1 - C / P.w) := by nlinarith [mul_nonneg hCw0 e0, mul_nonneg hCw0 q0]
    exact le_of_mul_le_mul_right (h1.trans h2) (by linarith)
  have a5 := hb (P.pp x) x.D p0 p2 hx.D0 (by linarith [E.hept]) s hx1
  have hG : P.G s x.D ≤ 2 * C * P.h ∧ 0 ≤ P.G s x.D := by
    obtain ⟨j1, j2, j3⟩ := E.K.J1 hx.D0 (by linarith [E.hept])
    by_cases hJ : s + 1 ≤ P.J x.D
    · have : P.G s x.D = 0 := if_pos ((j3 hx1).1.mpr hJ)
      rw [this]; exact ⟨by positivity, le_rfl⟩
    · obtain ⟨g1, g2, -⟩ := (j3 hx1).2.2 (by omega)
      refine ⟨g2.trans ?_, g1⟩
      rw [div_le_iff₀ w0]
      have h1 : (s:ℝ) + 1 - P.J x.D ≤ 2 * P.w := by
        have h2 := (abs_le.mp hx.wm).2
        rw [hs] at h2; push_cast at h2
        have h3 : (1:ℝ) ≤ P.J x.D := by exact_mod_cast j1
        have h4 : P.et * P.w ≤ 1 * P.w := by gcongr; linarith [E.N.et1, E.N.d1]
        linarith
      calc C * P.h * ((s:ℝ) + 1 - P.J x.D) ≤ C * P.h * (2 * P.w) := by gcongr
        _ = _ := by ring
  have a6 : Cb * P.pp x * P.G s x.D ≤ P.pp x := by
    have h1 : Cb * P.G s x.D ≤ 1 := by
      calc Cb * P.G s x.D ≤ Cb * (2 * C * δ) := by gcongr; exact hG.1.trans (by gcongr; exact E.N.hle)
        _ ≤ 1 := by linarith
    calc _ = Cb * P.G s x.D * P.pp x := by ring
      _ ≤ 1 * P.pp x := by gcongr
      _ = _ := one_mul _
  have a7 : C * (κ * P.h * P.pp x) * |1 - P.ll x l| ≤ P.pp x := by
    have h1 : C * (κ * P.h * P.pp x) = (C * P.h) * κ * P.pp x := by ring
    rw [h1]
    calc _ ≤ (1 / 3000) * (1 / 2) * P.pp x * 1 := by gcongr
      _ ≤ _ := by linarith
  have a8 : |(if l = i then P.zz x l - P.ll x l else P.zz x l) - P.zz x l| ≤ P.ll x l := by
    split
    · rw [show P.zz x l - P.ll x l - P.zz x l = -P.ll x l by ring, abs_neg, abs_of_nonneg hl.1]
    · rw [sub_self, abs_zero]; exact hl.1
  have hD : (P.child κ x i).D = x.D + κ * P.h * P.pp x := rfl
  rw [hD]
  rw [hy] at a4
  obtain ⟨c1, c2⟩ := abs_le.mp hc; obtain ⟨c3, c4⟩ := abs_le.mp a8; obtain ⟨c5, c6⟩ := abs_le.mp a4; obtain ⟨c7, c8⟩ := abs_le.mp a5
  have h9 : 2 * C / P.w * e = 2 * (C / P.w) * e := by ring
  have hr3 := mul_le_mul_of_nonneg_right P.r3' p0
  have t0 := (le_max_left _ _).trans hτ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Env
end Corner
