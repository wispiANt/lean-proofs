module

public import FixedProof.Corner.MainBd
public import FixedProof.Corner.MainGb
public import FixedProof.Corner.CalcPhi
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The smallness facts in one structure, and the proportions `z / m`, `(D - z) / (n - m)` in the window. -/
open Finset
namespace Corner

/-- everything from Lemma 1 that is used. `C` depends on `r`, `δ` is as small as we like. -/
structure Base (r : ℕ) (C δ : ℝ) (P : Dat r) : Prop where
  C1 : 1 ≤ C
  h0 : 0 < P.h
  hs : P.h ≤ P.sg
  a1 : |1 / r - P.a - P.h| ≤ C * P.h ^ 2
  b1 : |P.b - 1 / r - P.h| ≤ C * P.h ^ 2
  w1 : |P.w - P.t / (r * P.h)| ≤ C * P.h * P.w
  nw : (1 - C * P.h) * P.w ≤ P.n - P.w
  tw : P.t ≤ P.w
  wt : P.w ≤ (P.t : ℝ) ^ 2
  st : 1 ≤ P.sg ^ 3 * P.t
  sw : 1 ≤ C * P.sg ^ 3 * (P.w * P.h)
  lw : Real.log P.w ≤ C * P.sg ^ 2 * (P.w * P.h ^ 2)
  ch : Real.exp (-(P.t * P.h / C)) ≤ P.chi
  s0 : 0 < P.sg
  se : P.sg ≤ P.ep
  ee : P.ep ≤ P.et
  ed : P.et ≤ δ
  e2 : P.ep ^ 2 = P.sg
  t2 : P.et ^ 2 = P.ep
  tt : 1 / δ ≤ P.t

theorem base_ev (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → Ev r (Base r C δ) := by
  obtain ⟨C, hC, H⟩ := dat_bounds r
  refine ⟨C, hC, fun δ hδ => ((H.and (ev_et r hδ)).and (ev_t r (1 / δ))).imp fun P hP => ?_⟩
  obtain ⟨⟨⟨h1, h2, h3, h4, -, h6, -, h8, h9, h10, h11, h12, h13, h14⟩, h15, h16, h17, h18, h19, h20⟩, h21⟩ := hP
  exact ⟨hC, h1, h2, h3, h4, h6, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩

namespace Base
variable {r : ℕ} {C δ : ℝ} {P : Dat r} (B : Base r C δ P)
include B

theorem C0 : 0 < C := lt_of_lt_of_le one_pos B.C1
theorem p0 : 0 < P.ep := B.s0.trans_le B.se
theorem t0 : 0 < P.et := B.p0.trans_le B.ee
theorem d0 : 0 < δ := B.t0.trans_le B.ed
theorem r3 : (3:ℝ) ≤ r := by exact_mod_cast P.r3
theorem r0 : (0:ℝ) < r := by linarith [B.r3]
theorem T3 : (3:ℝ) ≤ P.t := by exact_mod_cast P.t3
theorem w3 : 3 ≤ P.w := B.T3.trans B.tw
theorem w0 : 0 < P.w := by linarith [B.w3]
theorem h_e : P.h ≤ P.et := B.hs.trans (B.se.trans B.ee)
theorem h_d : P.h ≤ δ := B.h_e.trans B.ed
theorem s_ee : P.sg ≤ P.et ^ 2 := by rw [B.t2]; exact B.se

theorem log1 : 1 ≤ Real.log P.w := by
  have : Real.exp 1 ≤ P.w := by linarith [Real.exp_one_lt_d9, B.w3]
  have := Real.log_le_log (Real.exp_pos 1) this
  rwa [Real.log_exp] at this

/-- `1 / w ≤ C σ² h²` -/
theorem iw : 1 / P.w ≤ C * P.sg ^ 2 * P.h ^ 2 := by
  rw [div_le_iff₀ B.w0]; have := B.log1; have := B.lw; linarith

theorem t_lo (hδ : C * δ ≤ 1 / 2) : r * P.h * P.w / 2 ≤ P.t := by
  have h := (abs_le.1 B.w1).2
  have : C * P.h ≤ 1 / 2 := (mul_le_mul_of_nonneg_left B.h_d B.C0.le).trans hδ
  have h1 : P.w / 2 ≤ P.t / (r * P.h) := by nlinarith [B.w0]
  rw [le_div_iff₀ (mul_pos B.r0 B.h0)] at h1; linarith

theorem t_hi (hδ : C * δ ≤ 1 / 2) : (P.t : ℝ) ≤ 2 * r * P.h * P.w := by
  have h := (abs_le.1 B.w1).1
  have : C * P.h ≤ 1 / 2 := (mul_le_mul_of_nonneg_left B.h_d B.C0.le).trans hδ
  have h1 : P.t / (r * P.h) ≤ 2 * P.w := by nlinarith [B.w0]
  rw [div_le_iff₀ (mul_pos B.r0 B.h0)] at h1; linarith

/-- `ηt` is large -/
theorem et_big (hδ : δ ≤ 1 / 2) : 1 / δ ≤ P.et * P.t := by
  have h1 := B.st
  have e1 : P.et ≤ 1 := B.ed.trans (by linarith)
  have e0 := B.t0
  have h2 : P.sg ^ 3 ≤ P.et ^ 2 := by
    have : P.sg ^ 3 ≤ P.sg := pow_le_of_le_one B.s0.le ((B.se.trans B.ee).trans e1) (by norm_num)
    exact this.trans B.s_ee
  have ht : (0:ℝ) < P.t := by linarith [B.T3]
  have h3 : 1 ≤ P.et ^ 2 * P.t := h1.trans (by gcongr)
  rw [div_le_iff₀ B.d0]
  have : 0 < P.et * P.t := by positivity
  calc 1 ≤ P.et ^ 2 * P.t := h3
    _ = P.et * P.t * P.et := by ring
    _ ≤ _ := by gcongr; exact B.ed

end Base

/-- the wider window -/
structure W3 {r : ℕ} (P : Dat r) (m : ℕ) (D : ℝ) : Prop where
  mw : |(m : ℝ) - P.w| ≤ 3 * P.et * P.w
  D0 : (P.d : ℝ) ≤ D
  D1 : D ≤ P.d + 3 * P.et * P.t

/-- the proportions in the window -/
theorem props {r : ℕ} {C : ℝ} (hC : 1 ≤ C) (hr : 3 ≤ r) : ∃ K δ₀ : ℝ, 1 ≤ K ∧ 0 < δ₀ ∧ ∀ δ ≤ δ₀, ∀ P : Dat r, Base r C δ P →
    ∀ m D, W3 P m D → m < P.n ∧ (1 - 4 * P.et) * P.w ≤ m ∧ (m : ℝ) ≤ 2 * P.w ∧ (1 - 4 * P.et) * P.w ≤ ((P.n - m : ℕ) : ℝ) ∧
    ((P.n - m : ℕ) : ℝ) = P.n - m ∧
    ∀ s : ℝ, |(P.x m + s) / m - (1 / r - P.h) - s / m| ≤ K * (P.et * P.h) ∧
      |(D - (P.x m + s)) / ((P.n - m : ℕ) : ℝ) - (1 / r + P.h) + s / ((P.n - m : ℕ) : ℝ)| ≤ K * (P.et * P.h) := by
  have hC0 : 0 < C := by linarith
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨14 * r + 8 * C + 20, 1 / (100 * C), by linarith, by positivity, fun δ hδ P B m D W => ?_⟩
  have h0 := B.h0; have e0 := B.t0; have w0 := B.w0; have he := B.h_e
  have d1 : C * δ ≤ 1 / 100 := by
    calc C * δ ≤ C * (1 / (100 * C)) := by gcongr
      _ = _ := by field_simp
  have δ1 : δ ≤ 1 / 100 := by nlinarith [B.d0]
  have e1 : P.et ≤ 1 / 100 := B.ed.trans δ1
  have ce : C * P.h ≤ P.et := by
    have h1 : P.h ≤ P.et * δ := by
      calc P.h ≤ P.et ^ 2 := B.hs.trans B.s_ee
        _ = P.et * P.et := by ring
        _ ≤ _ := by gcongr; exact B.ed
    calc C * P.h ≤ C * (P.et * δ) := by gcongr
      _ = P.et * (C * δ) := by ring
      _ ≤ P.et * 1 := by gcongr; linarith
      _ = _ := mul_one _
  have mw := abs_le.1 W.mw
  have nw := B.nw
  have ew : 0 < P.et * P.w := by positivity
  have mlo : (1 - 4 * P.et) * P.w ≤ m := by nlinarith
  have mhi : (m:ℝ) ≤ 2 * P.w := by nlinarith
  have Nlo : (1 - 4 * P.et) * P.w ≤ (P.n:ℝ) - m := by nlinarith
  have hlf : P.w / 2 ≤ (1 - 4 * P.et) * P.w := by nlinarith
  have m0 : (0:ℝ) < m := by linarith
  have N0 : (0:ℝ) < (P.n:ℝ) - m := by linarith
  have mn : m < P.n := by have : (m:ℝ) < P.n := by linarith
                          exact_mod_cast this
  have cN : ((P.n - m : ℕ) : ℝ) = P.n - m := by rw [Nat.cast_sub mn.le]
  rw [cN]
  refine ⟨mn, mlo, mhi, Nlo, rfl, fun s => ?_⟩
  have thi := B.t_hi (by linarith)
  have t0 : (0:ℝ) < P.t := by linarith [B.T3]
  have eh : 0 < P.et * P.h := by positivity
  have ch2 : C * P.h ^ 2 ≤ P.et * P.h := by nlinarith
  have ch3 : C * P.h ^ 2 ≤ P.h := ch2.trans (mul_le_of_le_one_left h0.le (by linarith))
  have key : ∀ X Y : ℝ, 0 < X → |Y| ≤ 3 * P.et * P.w → P.w / 2 ≤ X → |Y / X| ≤ 6 * P.et := fun X Y hX hY hw => by
    rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]; nlinarith
  constructor
  · have e : (P.x m + s) / m - (1 / r - P.h) - s / m = -((1 / r - P.a - P.h) + (1 / r - P.a) * ((P.w - m) / m)) := by
      have h1 := P.wt
      have : (P.t:ℝ) = P.w * (1 - r * P.a) := h1.symm
      have r0 := B.r0
      rw [Dat.x, this]; field_simp; ring
    rw [e, abs_neg]
    refine (abs_add_le _ _).trans ?_
    have k1 := key m (P.w - m) m0 (by rw [abs_sub_comm]; exact W.mw) (by linarith)
    have k2 : |1 / r - P.a| ≤ 2 * P.h := by
      have := abs_le.1 B.a1; rw [abs_le]; constructor <;> linarith only [this.1, this.2, ch3, h0]
    rw [abs_mul]
    calc _ ≤ C * P.h ^ 2 + 2 * P.h * (6 * P.et) := by gcongr; exact B.a1
      _ ≤ 13 * (P.et * P.h) := by linarith
      _ ≤ _ := by gcongr; linarith
  · have e : (D - (P.x m + s)) / ((P.n:ℝ) - m) - (1 / r + P.h) + s / ((P.n:ℝ) - m)
        = ((P.b - 1 / r - P.h) + (P.b - 1 / r) * ((m - P.w) / (P.n - m))) + (D - P.d) / (P.n - m) := by
      have h1 : (P.t:ℝ) = P.w * (1 - r * P.a) := P.wt.symm
      have h2 : (P.d:ℝ) = P.w * P.a + (P.n - P.w) * P.b := P.wd.symm
      have r0 := B.r0
      rw [Dat.x, h1, h2]; field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have k1 := key ((P.n:ℝ) - m) (m - P.w) N0 W.mw (by linarith)
    have k2 : |P.b - 1 / r| ≤ 2 * P.h := by
      have := abs_le.1 B.b1; rw [abs_le]; constructor <;> linarith only [this.1, this.2, ch3, h0]
    have k3 : |(D - P.d) / ((P.n:ℝ) - m)| ≤ 12 * r * (P.et * P.h) := by
      rw [abs_div, abs_of_pos N0, abs_of_nonneg (by linarith [W.D0]), div_le_iff₀ N0]
      calc D - P.d ≤ 3 * P.et * P.t := by linarith [W.D1]
        _ ≤ 3 * P.et * (2 * r * P.h * P.w) := by gcongr
        _ = 12 * r * (P.et * P.h) * (P.w / 2) := by ring
        _ ≤ _ := by gcongr; linarith
    rw [abs_mul]
    calc _ ≤ C * P.h ^ 2 + 2 * P.h * (6 * P.et) + 12 * r * (P.et * P.h) := by gcongr; exact B.b1
      _ ≤ (13 + 12 * r) * (P.et * P.h) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) eh.le

end Corner
