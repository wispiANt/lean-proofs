module

public import FixedProof.Corner.MainMass

@[expose] public section

/-! The envelope near the turn: `F_m(B_m) = F_J(x_J)`, and `F_j(x_j)` changes little just below the turn. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C M : ℝ} {P : Dat r}

/-- `J(d)` -/
noncomputable def Dat.Jd (P : Dat r) : ℕ := P.J P.d

namespace Env
variable (E : Env δ C P)
include E

theorem sgw : 100 ≤ P.sg * P.w := by
  have h1 := E.N.sw
  have h2 : 0 < P.sg * P.w := mul_pos E.N.sg0 E.N.w0
  have := mul_le_mul_of_nonneg_right E.N.d1 h2.le
  linarith

theorem J_near : |(P.Jd : ℝ) - P.w| ≤ 2 * C * (P.sg * P.w) := by
  refine E.K.J0.trans ?_
  have N := E.N
  have h1 : P.w * P.h ≤ P.sg * P.w := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right N.hs N.w0.le
  have h2 : 1 / P.h ≤ P.sg * P.w := by
    rw [div_le_iff₀ N.h0]
    have h3 := N.wsh
    have h4 : 0 < P.sg * P.w * P.h := mul_pos (mul_pos N.sg0 N.w0) N.h0
    have := mul_le_mul_of_nonneg_right N.d1 h4.le
    linarith
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) E.C0.le
  linarith

theorem ept : 0 ≤ P.ep * P.t := mul_nonneg E.N.ep0.le P.t0.le

theorem Jfact {s : ℕ} (hw : P.Win s P.d) : (0 ≤ P.g s P.d ↔ s + 1 ≤ P.Jd) ∧
    (P.Jd < s + 1 → 0 ≤ P.G s P.d ∧ P.G s P.d ≤ C * P.h * ((s : ℝ) + 1 - P.Jd) / P.w ∧
        0 ≤ P.B (s + 1) P.d - P.x (s + 1) ∧ P.B (s + 1) P.d - P.x (s + 1) ≤ C * P.h * ((s : ℝ) + 1 - P.Jd) ^ 2 / P.w) := by
  obtain ⟨-, -, h⟩ := E.K.J1 le_rfl (by linarith [E.ept])
  exact ⟨(h hw).1, (h hw).2.2⟩

theorem J1 : 1 ≤ P.Jd := (E.K.J1 le_rfl (by linarith [E.ept])).1

/-- a width within `M σ w` of `w` is in the window -/
theorem win_M (hM : M * δ ≤ 1) (hM0 : 0 ≤ M) {s : ℕ} {q : ℝ} (hs : |(s : ℝ) - P.w| ≤ M * (P.sg * P.w) + q * (P.sg * P.w)) (hq : q ≤ 1 / 2) :
    |(s : ℝ) - P.w| ≤ 3 / 2 * P.et * P.w := by
  have N := E.N
  refine hs.trans ?_
  have h1 : M * P.sg ≤ P.et := by
    calc M * P.sg ≤ M * (δ * P.et) := by gcongr; exact N.se
      _ = (M * δ) * P.et := by ring
      _ ≤ 1 * P.et := by gcongr; exact N.et0.le
      _ = _ := one_mul _
  have h2 : P.sg ≤ P.et := by
    have := N.se; have := mul_le_mul_of_nonneg_right N.d1 N.et0.le; linarith [N.et0]
  have h3 : q * P.sg ≤ 1 / 2 * P.et := by
    calc q * P.sg ≤ 1 / 2 * P.sg := by gcongr; exact N.sg0.le
      _ ≤ _ := by linarith
  have := mul_le_mul_of_nonneg_right (add_le_add h1 h3) N.w0.le
  linarith

theorem win_M' (hM : M * δ ≤ 1) (hM0 : 0 ≤ M) {s : ℕ} (hs : |(s : ℝ) - P.w| ≤ M * (P.sg * P.w)) : P.Win s P.d :=
  E.win_d ((E.win_M hM hM0 (q := 0) (by linarith) (by norm_num)).trans (by
    have := mul_pos E.N.et0 E.N.w0; linarith))

theorem B_J (hM : 2 * C * δ ≤ 1 / 2) : P.B P.Jd P.d = P.x P.Jd := by
  have h1 := E.J1
  have h2 := E.J_near
  have h3 := E.sgw
  have hC := E.C0
  obtain ⟨s, hs⟩ : ∃ s, P.Jd = s + 1 := ⟨P.Jd - 1, by omega⟩
  have hw : P.Win s P.d := by
    refine E.win_M' (M := 2 * C + 1) (by linarith [E.N.d1]) (by linarith) ?_
    rw [hs] at h2; push_cast at h2
    obtain ⟨h4, h5⟩ := abs_le.mp h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 := (E.Jfact hw).1.mpr hs.ge
  rw [hs]
  change (if 0 ≤ P.g s P.d then P.x (s + 1) else _) = _
  rw [if_pos h4]

theorem B_step {s : ℕ} (hw : P.Win s P.d) (hs : P.Jd ≤ s) :
    P.B (s + 1) P.d = P.B s P.d + P.H s P.d (P.B s P.d) := by
  have h4 : ¬ 0 ≤ P.g s P.d := fun h => by have := (E.Jfact hw).1.mp h; omega
  change (if 0 ≤ P.g s P.d then P.x (s + 1) else _) = _
  rw [if_neg h4]

/-- the envelope above the turn, at `D = d` -/
theorem env_B (hM : 2 * C ≤ M) (hMd : 10 * C * M ^ 2 * δ ≤ 1) (hM1 : M * δ ≤ 1 / 2) {s : ℕ} (hs : P.Jd ≤ s) :
    |(s : ℝ) - P.w| ≤ M * (P.sg * P.w) → P.x s ≤ P.B s P.d ∧ P.B s P.d ≤ P.x s + P.sg * P.t ∧
      P.F s P.d (P.B s P.d) = P.F P.Jd P.d (P.x P.Jd) := by
  have N := E.N
  have hC := E.C0
  have M0 : 0 < M := by linarith
  have s0 := N.sg0
  have w0 := N.w0
  have h0 := N.h0
  have t0 := P.t0
  have hBJ := E.B_J (by have := mul_le_mul_of_nonneg_right hM N.d0.le; linarith)
  induction s, hs using Nat.le_induction with
  | base =>
    intro _
    rw [hBJ]
    exact ⟨le_rfl, by have := mul_pos s0 t0; linarith, rfl⟩
  | succ s hs ih =>
    intro hw
    push_cast at hw
    have hsJ : (P.Jd : ℝ) ≤ s := by exact_mod_cast hs
    obtain ⟨j1, j2⟩ := abs_le.mp E.J_near
    obtain ⟨w1, w2⟩ := abs_le.mp hw
    have hh : 2 * C * (P.sg * P.w) ≤ M * (P.sg * P.w) := by gcongr
    have hw' : |(s : ℝ) - P.w| ≤ M * (P.sg * P.w) := abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨i1, i2, i3⟩ := ih hw'
    have hW := E.win_M' (by linarith) M0.le hw'
    have hset : P.sg * P.t ≤ 2 * P.et * P.t := by
      have h1 := N.se; have h2 := mul_le_mul_of_nonneg_right N.d1 N.et0.le
      have h3 : P.sg ≤ 2 * P.et := by linarith [N.et0]
      exact mul_le_mul_of_nonneg_right h3 t0.le
    have hR : P.Rk s (P.B s P.d) := abs_le.mpr ⟨by linarith [mul_pos s0 t0], by linarith⟩
    obtain ⟨-, -, b1, b2⟩ := (E.Jfact hW).2 (by omega)
    refine ⟨by linarith, ?_, ?_⟩
    · have h1 : (s:ℝ) + 1 - P.Jd ≤ 2 * M * (P.sg * P.w) := by linarith
      have h2 : C * P.h * ((s : ℝ) + 1 - P.Jd) ^ 2 / P.w ≤ C * P.h * (2 * M * (P.sg * P.w)) ^ 2 / P.w := by
        gcongr
        linarith
      have h3 : C * P.h * (2 * M * (P.sg * P.w)) ^ 2 / P.w = 4 * C * M ^ 2 * P.sg * P.sg * (P.w * P.h) := by field_simp; ring
      have h4 : P.w * P.h ≤ 1.1 * P.t := by
        have h5 := N.t2
        have h6 : P.t / (r:ℝ) ≤ P.t := div_le_self t0.le (by linarith [P.r3'])
        have := mul_le_mul_of_nonneg_right N.d1 (mul_pos w0 h0).le
        linarith
      have h5 : P.sg ≤ δ := by
        have h1 := N.se
        have : δ * P.et ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith [N.et1, N.d1]) N.d0.le
        linarith
      have h6 : 4 * C * M ^ 2 * P.sg ≤ 4 / 10 := by
        have : 4 * C * M ^ 2 * P.sg ≤ 4 * C * M ^ 2 * δ := by gcongr
        linarith
      have h7 : 4 * C * M ^ 2 * P.sg * P.sg * (P.w * P.h) ≤ 4 / 10 * P.sg * (1.1 * P.t) := by gcongr
      have := mul_pos s0 t0
      linarith
    · rw [E.B_step hW hs, E.K.Hs hW hR, i3]

/-- just below the turn -/
theorem env_low (hM1 : (2 * C + r + 2) * δ ≤ 1 / 2) {a : ℕ} (ha : a ≤ r) (haJ : a ≤ P.Jd) :
    P.Win (P.Jd - a) P.d ∧ -((a + 1) * (C * P.h / P.w)) ≤ -P.g (P.Jd - a) P.d ∧
    P.F P.Jd P.d (P.x P.Jd) ≤ P.F (P.Jd - a) P.d (P.x (P.Jd - a)) * Real.exp (a * (18 * (r + 1) * C * (P.h ^ 2 / P.w))) := by
  have N := E.N
  have hC := E.C0
  have w0 := N.w0
  have h0 := N.h0
  have hr0 := P.r0
  obtain ⟨j1, j2⟩ := abs_le.mp E.J_near
  have sw := E.sgw
  have Wa : ∀ b : ℕ, b ≤ r + 1 → b ≤ P.Jd → P.Win (P.Jd - b) P.d := fun b hb hb' => by
    refine E.win_M' (M := 2 * C + r + 1) (by have := N.d0; linarith) (by positivity) ?_
    rw [Nat.cast_sub hb']
    have h1 : (b:ℝ) ≤ r + 1 := by exact_mod_cast hb
    have h2 : (r + 1 : ℝ) * 1 ≤ (r + 1) * (P.sg * P.w) := by gcongr; linarith
    have h3 : (0:ℝ) ≤ b := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have WJ : P.Win P.Jd P.d := by simpa using Wa 0 (by omega) (by omega)
  have X0 : ∀ m, P.Rk m (P.x m) := fun m => by
    unfold Dat.Rk; rw [sub_self, abs_zero]; have := N.et0; have := P.t0; positivity
  induction a with
  | zero =>
    refine ⟨by simpa using WJ, ?_, ?_⟩
    · have h1 : ¬ 0 ≤ P.g P.Jd P.d := fun h => by have := (E.Jfact WJ).1.mp h; omega
      push Not at h1
      have : 0 ≤ (((0:ℕ):ℝ) + 1) * (C * P.h / P.w) := by positivity
      rw [Nat.sub_zero]; linarith
    · simp
  | succ a ih =>
    obtain ⟨i1, i2, i3⟩ := ih (by omega) (by omega)
    obtain ⟨s, hs⟩ : ∃ s, P.Jd - a = s + 1 := ⟨P.Jd - a - 1, by omega⟩
    have hs' : P.Jd - (a + 1) = s := by omega
    have W1 : P.Win s P.d := by have := Wa (a + 1) (by omega) haJ; rwa [hs'] at this
    rw [hs] at i1 i2 i3
    rw [hs']
    have g1 := (E.K.g1 W1 i1).2
    have g0 : 0 ≤ P.g s P.d := (E.Jfact W1).1.mpr (by omega)
    have g2 : P.g s P.d ≤ (r + 1) * (C * P.h / P.w) := by
      have : ((a:ℝ) + 2) ≤ r + 1 := by have : (a:ℝ) + 1 ≤ r := by exact_mod_cast ha
                                       linarith
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ C * P.h / P.w by positivity)
      linarith
    refine ⟨W1, by push_cast; linarith, i3.trans ?_⟩
    have hF : P.F (s + 1) P.d (P.x (s + 1)) ≤ P.F s P.d (P.x s) * Real.exp (18 * (r + 1) * C * (P.h ^ 2 / P.w)) := by
      have hH := E.K.Hs W1 (X0 s)
      have e : P.x (s + 1) - (P.x s + P.H s P.d (P.x s)) = P.g s P.d / r := by
        rw [P.x_succ]; unfold Dat.g; field_simp; ring
      have hg : 0 ≤ P.g s P.d / r := by positivity
      have hR : P.Rk (s + 1) (P.x s + P.H s P.d (P.x s)) := by
        have h1 : P.g s P.d / r ≤ 1 := by
          have h2 : (r + 1) * (C * P.h / P.w) ≤ 1 := by
            have h3 : (r + 1) * (C * P.h / P.w) = ((r + 1) * C * P.h) * (1 / P.w) := by ring
            rw [h3]
            have h4 : (r + 1) * C * P.h ≤ 1 := by
              have : (r + 1) * C * P.h ≤ (r + r) * C * δ := by gcongr; linarith [P.r3']; exact N.hle
              linarith [E.rCd]
            have h5 : 1 / P.w ≤ 1 := by rw [div_le_one w0]; linarith [N.w100]
            calc _ ≤ 1 * (1:ℝ) := by gcongr
              _ = 1 := one_mul _
          rw [div_le_one hr0]; linarith [P.r3']
        have := E.ett
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 := (E.growth i1 hR (X0 (s + 1)) (by linarith)).2
      rw [hH, e] at h1
      refine h1.trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (E.Fpos W1 (X0 s)).le
      calc 2 * P.L * (P.g s P.d / r) ≤ 2 * (9 * r * P.h) * ((r + 1) * (C * P.h / P.w) / r) := by
            gcongr; exact N.L_le
        _ = _ := by field_simp; ring
    calc _ ≤ P.F s P.d (P.x s) * Real.exp (18 * (r + 1) * C * (P.h ^ 2 / P.w)) * Real.exp (a * (18 * (r + 1) * C * (P.h ^ 2 / P.w))) := by
          gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf

end Env
end Corner
