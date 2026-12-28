module

public import FixedProof.Corner.CalcTB
public import FixedProof.Corner.CalcW

@[expose] public section

/-! Lemma 11 (e), part 3: from masses to radii at width `s + 1`. -/
open Finset
namespace Corner
variable {r : ℕ} {K K' K₂ M M' C B A0 : ℝ} {P : Dat r} {s : ℕ} {D z l X : ℝ} {u v : ℕ → ℝ}

/-- IVT for a function with slope at least `W / 2` near `c` (as `Nb.solve` in `CalcRowD`) -/
theorem Nb.solveT {m : ℕ} {c T e : ℝ} (N : Nb M P m D c) (hM : 2 * M * P.h ≤ 1) (e0 : 0 ≤ e) (e3 : e ≤ 3)
    (hT : |T - P.F m D c| ≤ e * P.W m D c / 2) : ∃ c', |c' - c| ≤ e ∧ P.F m D c' = T := by
  have W0 := N.pos
  have up := N.slope (y := c) (y' := c + e) (by rw [sub_self, abs_zero]; norm_num) (by rw [add_sub_cancel_left, abs_of_nonneg e0]; exact e3)
  have dn := N.slope (y := c) (y' := c - e) (by rw [sub_self, abs_zero]; norm_num) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg e0]; exact e3)
  rw [add_sub_cancel_left, abs_of_nonneg e0] at up
  rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg e0] at dn
  have k : M * P.h * P.W m D c * e ≤ 1 / 2 * P.W m D c * e := by gcongr; linarith
  have up := (abs_le.1 up).1; have dn := (abs_le.1 dn).2
  have hT := abs_le.1 hT
  have cont : ContinuousOn (P.F m D) (Set.Icc (c - e) (c + e)) := fun y hy =>
    (N.dF y (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])).1.continuousAt.continuousWithinAt
  obtain ⟨c', hc', hc⟩ := intermediate_value_Icc (by linarith) cont ⟨by linarith, by linarith⟩
  exact ⟨c', by rw [abs_le]; constructor <;> linarith [hc'.1, hc'.2], hc⟩

theorem WF.inj {m : ℕ} (wf : WF K P m D) {y y' : ℝ} (h : |y - P.x m| ≤ 3 * P.et * P.t) (h' : |y' - P.x m| ≤ 3 * P.et * P.t)
    (e : P.F m D y = P.F m D y') : y = y' := by
  have e0 := wf.et0
  have h := abs_le.1 h; have h' := abs_le.1 h'
  exact wf.F_strict.injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ e

theorem WF.rad_eqT {m : ℕ} (wf : WF K P m D) {y N : ℝ} (h : |y - P.x m| ≤ 3 * P.et * P.t) (e : P.F m D y = N) : P.rad m D N = y := by
  have ex : ∃ z, |z - P.x m| ≤ 3 * P.et * P.t ∧ P.F m D z = N := ⟨y, h, e⟩
  rw [Dat.rad, dif_pos ex]
  exact wf.inj ex.choose_spec.1 h (ex.choose_spec.2.trans e.symm)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **the row error in terms of `J`** -/
theorem Rw.T_J (R : Rw K K₂ M C P s D u v z l) (RB : RwB B P s D u v z l) (hM : 2 * M * P.h ≤ 1) (l2 : l ≤ 2)
    (wf1 : WF K' P (s + 1) D) (nb1 : Nb M' P (s + 1) D z) (hM' : 2 * M' * P.h ≤ 1) (hA0 : 0 ≤ A0) (hAe : 10 * A0 * P.et ≤ 1)
    (near : |P.W (s + 1) D z - P.W s D z| ≤ A0 * P.et * P.W s D z) (hX : P.RowX s D u v X) :
    |(X - z - P.Hc s D l z) * P.W s D z| ≤ 3 * |P.Jr s D u v z / ((P.n - s : ℕ) : ℝ)| ∧
    |(X - z - P.Hc s D l z) * P.W s D z - P.Jr s D u v z / ((P.n - s : ℕ) : ℝ)| ≤
      (2 * M' + 3 * A0) * P.et * |P.Jr s D u v z / ((P.n - s : ℕ) : ℝ)| := by
  have wf := R.pu.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have w1 := sm.w1; have e0 := sm.e0; have et0 := wf.et0; have eb := wf.eb
  have W0 := R.nb.pos
  have W0' := nb1.pos
  have M0 : 0 ≤ M' := by
    have := (abs_nonneg _).trans (nb1.W3 z (by simp))
    by_contra hh; push_neg at hh
    have : M' * P.h * P.W (s + 1) D z < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hh h0) W0'
    linarith
  have ta : P.ta s D z = P.ts * P.W s D z := rfl
  have ts0 : 0 < P.ts := by rw [Dat.ts]; positivity
  have tse : P.ts ≤ 1 / 300 := by
    have : P.ts ≤ 1 / P.w := by
      rw [Dat.ts, ← one_div]; exact one_div_le_one_div_of_le w0 (le_self_pow₀ w1 (by norm_num))
    refine this.trans (sm.iw1.trans ?_); nlinarith [sm.e2, sm.h1]
  have N2 := wf.N2
  have N0 : 0 < ((P.n - s : ℕ) : ℝ) := by linarith
  have hz6 : |z - P.x s| ≤ 6 * P.et * P.t := R.pu.hz.trans (by linarith)
  have rz := abs_le.1 R.row.rz
  have xx : 0 ≤ P.x (s + 1) - P.x s ∧ P.x (s + 1) - P.x s ≤ 1 / 3 := by
    have := sm.r3
    rw [x_succ, add_sub_cancel_left]
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) this⟩
  have near3 : ∀ y, |y - z| ≤ 3 → |y - P.x (s + 1)| ≤ 3 * P.et * P.t := fun y hy => by
    have hy := abs_le.1 hy
    rw [abs_le]; constructor <;> linarith
  -- the quotient `W' / W`
  have nr : A0 * P.et * P.W s D z ≤ 1 / 10 * P.W s D z := by gcongr; linarith
  have near' := abs_le.1 near
  -- the first section
  obtain ⟨d0, d1, dJ⟩ := R.J_l RB hM l2
  have d1' := abs_le.1 d1
  have l0 := RB.l0
  have lW : l * P.W s D z ≤ 2 * P.W s D z := by gcongr
  have lW0 : 0 ≤ l * P.W s D z := by positivity
  have d2 : M * P.h * P.W s D z * l ≤ 1 / 2 * (l * P.W s D z) := by
    calc _ = M * P.h * (l * P.W s D z) := by ring
      _ ≤ _ := by gcongr; linarith
  have mass := R.mass
  set Δ := P.F s D z - P.F s D (z - l) with hΔ
  set N := ((P.n - s : ℕ) : ℝ) with hN
  set J := P.Jr s D u v z with hJ
  set W := P.W s D z with hW
  set W' := P.W (s + 1) D z with hW'
  set b := (D - z) / N with hb
  -- `0 ≤ b ≤ 1/2`
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) sm.r3
  have q0 : (0:ℝ) < 1 / r := by have := sm.r3; positivity
  have bv := abs_le.1 (wf.va z hz6).2
  have keh : K * (P.et * P.h) ≤ P.h := by
    calc _ = K * P.et * P.h := by ring
      _ ≤ 1 * P.h := by gcongr; exact sm.Ke
      _ = _ := one_mul _
  have b0 : 0 ≤ b := by linarith
  have b1 : b ≤ 1 / 2 := by linarith [sm.h1]
  -- `F_{s+1}(z)`
  obtain ⟨T0, T1⟩ := wf.tail_W hz6
  rw [ta] at T1
  have step := F_step P (show s < P.n from wf.mn) D z
  rw [← wf.cN] at step
  set τ := P.W s D (z - (P.t + 1 : ℕ)) * ((D - (z - (P.t + 1 : ℕ))) / N) with hτ
  have τb : 0 ≤ τ ∧ τ ≤ 5 * (P.ts * W) := by
    have e : (D - (z - ((P.t + 1 : ℕ):ℝ))) / N = b + ((P.t + 1 : ℕ):ℝ) / N := by rw [hb]; ring
    have x : ((P.t + 1 : ℕ):ℝ) / N ≤ 4 := by
      rw [div_le_iff₀ N0]; push_cast; linarith [wf.tw]
    have x0 : 0 ≤ ((P.t + 1 : ℕ):ℝ) / N := by positivity
    rw [hτ, e]
    refine ⟨mul_nonneg T0.le (by linarith), ?_⟩
    calc _ ≤ P.ts * W * 5 := mul_le_mul T1 (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  have tsW : P.ts * W ≤ 1 / 300 * W := by gcongr
  set Y := P.F s D z - b * Δ with hY
  have Y1 : |Y - P.F (s + 1) D z| ≤ 61 / 60 * W := by
    have e : Y - P.F (s + 1) D z = b * (W - Δ) - τ := by rw [step, hY]; ring
    have x : |W - Δ| ≤ 2 * W := by rw [abs_le]; constructor <;> linarith
    have : |b * (W - Δ)| ≤ 1 / 2 * (2 * W) := by rw [abs_mul, abs_of_nonneg b0]; gcongr
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg τb.1]; linarith
  have J1 : |J / N| ≤ 3 / 20 * W := by
    rw [abs_div, abs_of_pos N0, div_le_iff₀ N0]
    have x1 : 10 * (P.et * P.t) * (l * W) ≤ 10 * (1 / 300 * P.w) * (2 * W) := by gcongr; exacts [sm.e2, wf.tw]
    have x2 : 2 * P.w * P.ta s D z ≤ 2 * P.w * (1 / 300 * W) := by rw [ta]; gcongr
    have x3 : 3 / 20 * W * (P.w / 2) ≤ 3 / 20 * W * N := by gcongr
    have : 0 < P.w * W := by positivity
    linarith
  obtain ⟨y, hy, ey⟩ := nb1.solveT hM' (e := 3) (T := Y) (by norm_num) le_rfl (Y1.trans (by linarith))
  obtain ⟨x', hx', ex'⟩ := nb1.solveT hM' (e := 3) (T := Y + J / N) (by norm_num) le_rfl (by
    have e : Y + J / N - P.F (s + 1) D z = (Y - P.F (s + 1) D z) + J / N := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith)
  have eH : z + P.Hc s D l z = y := by
    have : P.rad (s + 1) D Y = y := wf1.rad_eqT (near3 y hy) ey
    show z + (P.rad (s + 1) D Y - z) = y
    rw [this]; ring
  have eX : X = x' := by
    refine wf1.inj ((show |X - P.x (s + 1)| ≤ 2 * P.et * P.t from hX.1).trans (by linarith)) (near3 _ hx') ?_
    rw [ex', hX.2, mass]
  subst eX
  have sl := nb1.slope hy hx'
  rw [ex', ey, add_sub_cancel_left, ← hW'] at sl
  have eT : X - z - P.Hc s D l z = X - y := by rw [← eH]; ring
  rw [eT]
  set T := X - y
  set j := J / N
  have c1 : M' * P.h * W' * |T| ≤ 1 / 2 * (|T| * W') := by
    calc _ = M' * P.h * (|T| * W') := by ring
      _ ≤ _ := by gcongr; linarith
  have aT : |T * W'| = |T| * W' := by rw [abs_mul, abs_of_pos W0']
  have aT2 : |T * W| = |T| * W := by rw [abs_mul, abs_of_pos W0]
  have c2 : |T| * W' ≤ 2 * |j| := by
    have := abs_sub_abs_le_abs_sub (T * W') j
    rw [abs_sub_comm, aT] at this
    linarith
  have Tn := abs_nonneg T
  have c3 : |T| * W ≤ 3 * |j| := by
    have : |T| * (9 / 10 * W) ≤ |T| * W' := by gcongr; linarith
    have := abs_nonneg j
    linarith
  rw [aT2]
  refine ⟨c3, ?_⟩
  have e : T * W - j = -(j - T * W') - T * (W' - W) := by ring
  rw [e]; refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul]
  have x1 : M' * P.h * W' * |T| ≤ M' * P.et * (2 * |j|) := by
    calc _ = M' * P.h * (|T| * W') := by ring
      _ ≤ _ := by gcongr; exact sm.he
  have x2 : |T| * |W' - W| ≤ A0 * P.et * (3 * |j|) := by
    calc _ ≤ |T| * (A0 * P.et * W) := by gcongr
      _ = A0 * P.et * (|T| * W) := by ring
      _ ≤ _ := by gcongr
  linarith
end Corner
