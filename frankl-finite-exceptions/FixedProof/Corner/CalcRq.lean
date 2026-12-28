module

public import FixedProof.Corner.CalcPro
public import FixedProof.Corner.CalcTwoB
public import FixedProof.Corner.CalcNb

@[expose] public section

/-! The quotient `rq y = W (y - 1) / W y` in the window: slope `Ds = (1/s + 1/N) / v`, value `1 - 2h/v`. -/
open Finset
namespace Corner
variable {r : ℕ} {K : ℝ} {P : Dat r} {s : ℕ} {D : ℝ}

noncomputable def Dat.rq (P : Dat r) (s : ℕ) (D y : ℝ) : ℝ := P.W s D (y - 1) / P.W s D y
noncomputable def Dat.dp (P : Dat r) (s : ℕ) (D y : ℝ) : ℝ := f0 s (P.n - s : ℕ) D (y - 1) - f0 s (P.n - s : ℕ) D y
noncomputable def Dat.dp1 (P : Dat r) (s : ℕ) (D y : ℝ) : ℝ := f1 s (P.n - s : ℕ) D (y - 1) - f1 s (P.n - s : ℕ) D y
/-- the paper's `D_*` -/
noncomputable def Dat.Ds (P : Dat r) (s : ℕ) : ℝ := (1 / s + 1 / ((P.n - s : ℕ) : ℝ)) / P.v

structure RqF (K C : ℝ) (P : Dat r) (s : ℕ) (D y : ℝ) : Prop where
  d1 : HasDerivAt (P.rq s D) (P.rq s D y * P.dp s D y) y
  d2 : HasDerivAt (fun y => P.rq s D y * P.dp s D y) (P.rq s D y * (P.dp s D y ^ 2 + P.dp1 s D y)) y
  pos : 0 < P.rq s D y
  le1 : P.rq s D y ≤ 1
  dpb : |P.dp s D y| ≤ K / P.w
  dd : |P.rq s D y * (P.dp s D y ^ 2 + P.dp1 s D y)| ≤ 2 * K ^ 2 / P.w ^ 2
  slope : |P.rq s D y * P.dp s D y - P.Ds s| ≤ C * (P.et * (1 / P.w)) + K / P.w ^ 2 * |y - P.x s|
  val : |P.rq s D y - (1 - P.lm)| ≤ C * (P.et * P.h) + K / P.w * |y - P.x s|

theorem WF.Ds_le (wf : WF K P s D) : 0 < P.Ds s ∧ P.Ds s ≤ 8 * r * (1 / P.w) ∧ 0 < P.v ∧ 1 / P.v ≤ 2 * r := by
  have sm := wf.sm; have w0 := sm.w0; have r3 := sm.r3
  have q0 : (0:ℝ) < 1 / r := by positivity
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  have v0 : 0 < P.v := by rw [Dat.v]; exact mul_pos q0 (by linarith)
  have v2 : 1 / P.v ≤ 2 * r := by
    have : 1 / 2 ≤ 1 - 1 / (r:ℝ) := by linarith
    calc 1 / (1 / (r:ℝ) * (1 - 1 / r)) ≤ 1 / (1 / (r:ℝ) * (1 / 2)) := by gcongr
      _ = _ := by field_simp
  have m2 := wf.m2; have N2 := wf.N2
  have m0 : (0:ℝ) < s := by linarith
  have N0 : (0:ℝ) < ((P.n - s : ℕ) : ℝ) := by linarith
  have a : 1 / (s:ℝ) ≤ 2 * (1 / P.w) := by
    calc 1 / (s:ℝ) ≤ 1 / (P.w / 2) := one_div_le_one_div_of_le (by positivity) m2
      _ = _ := by field_simp
  have b : 1 / ((P.n - s : ℕ) : ℝ) ≤ 2 * (1 / P.w) := by
    calc 1 / ((P.n - s : ℕ) : ℝ) ≤ 1 / (P.w / 2) := one_div_le_one_div_of_le (by positivity) N2
      _ = _ := by field_simp
  refine ⟨div_pos (by positivity) v0, ?_, v0, v2⟩
  rw [Dat.Ds, div_eq_mul_one_div]
  calc _ ≤ (2 * (1 / P.w) + 2 * (1 / P.w)) * (2 * r) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem WF.rqf (wf : WF K P s D) {C : ℝ} (hC : 2 * K + K ^ 2 + 8 * r * K ≤ C) {y : ℝ}
    (hy : y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t)) : RqF K C P s D y := by
  have sm := wf.sm; have w0 := sm.w0; have h0 := sm.h0; have K1 := sm.K0; have r3 := sm.r3; have e0 := sm.e0
  have K0 : 0 < K := by linarith
  have eb := wf.et0
  have hB := (wf.mem (P.x s + 6 * P.et * P.t) (by rw [add_sub_cancel_left, abs_of_nonneg (by linarith)])).2
  have S := wf.S
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  have my : y ∈ Set.Ioo (P.x s - 3 * P.t) (P.x s + P.t / (16 * r)) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have m1 : y - 1 ∈ Set.Ioo (P.x s - 3 * P.t) (P.x s + P.t / (16 * r)) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have mx := S.mem_z (wf.mem (P.x s) (by rw [sub_self, abs_zero]; linarith))
  have p := S.pos _ my; have p1 := S.pos _ m1
  have a1 : HasDerivAt (fun y => P.W s D (y - 1)) (f0 s (P.n - s : ℕ) D (y - 1) * P.W s D (y - 1)) y := by
    simpa using (S.dW _ m1).comp_sub_const y 1
  have a2 : HasDerivAt (fun y => f0 s (P.n - s : ℕ) D (y - 1)) (f1 s (P.n - s : ℕ) D (y - 1)) y := by
    simpa using (S.d1 _ m1).comp_sub_const y 1
  have d1 : HasDerivAt (P.rq s D) (P.rq s D y * P.dp s D y) y := by
    refine (a1.fun_div (S.dW _ my) p.ne').congr_deriv ?_
    rw [Dat.rq, Dat.dp]; field_simp
  have pos : 0 < P.rq s D y := div_pos p1 p
  -- `log rq = - Φ(ξ)`
  have lo := S.log_lo m1 my (by linarith)
  have le1 : P.rq s D y ≤ 1 := by
    rw [Dat.rq, div_le_one p]
    have : 0 ≤ P.h / K * (y - (y - 1)) := by rw [sub_sub_cancel]; positivity
    exact (Real.log_le_log_iff p1 p).1 (by linarith)
  have dpb : |P.dp s D y| ≤ K / P.w := by
    have := S.dPhi m1 my (by linarith)
    rw [sub_sub_cancel, mul_one] at this
    rw [Dat.dp, abs_sub_comm]; exact this
  have dp1b : |P.dp1 s D y| ≤ K / P.w ^ 2 := by
    have := S.dPhi1 m1 my (by linarith)
    rw [sub_sub_cancel, mul_one] at this
    rw [Dat.dp1, abs_sub_comm]; exact this
  have iw2 : 1 / P.w ^ 2 ≤ P.et * (1 / P.w) := by
    calc 1 / P.w ^ 2 = 1 / P.w * (1 / P.w) := by field_simp
      _ ≤ P.et * (1 / P.w) := by gcongr; exact sm.iw1.trans (mul_le_of_le_one_right e0.le (by linarith [sm.h1]))
  -- values at points between `y - 1` and `y`
  have far : ∀ u ∈ Set.Icc (y - 1) y, |f1 s (P.n - s : ℕ) D u + P.Ds s| ≤ K * (P.et * (1 / P.w)) + K / P.w ^ 2 * (|y - P.x s| + 1) ∧
      |f0 s (P.n - s : ℕ) D u - P.lm| ≤ K * (P.et * P.h) + K / P.w * (|y - P.x s| + 1) := fun u hu => by
    have mu : u ∈ Set.Ioo (P.x s - 3 * P.t) (P.x s + P.t / (16 * r)) := ⟨m1.1.trans_le hu.1, hu.2.trans_lt my.2⟩
    have hx0 : |P.x s - P.x s| ≤ 6 * P.et * P.t := by rw [sub_self, abs_zero]; linarith
    have v1 := wf.v1 _ hx0; have v0 := wf.v0 _ hx0
    have ux : |u - P.x s| ≤ |y - P.x s| + 1 := by
      have e : u - P.x s = (y - P.x s) + (u - y) := by ring
      rw [e]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    have q1 : |f1 s (P.n - s : ℕ) D u - f1 s (P.n - s : ℕ) D (P.x s)| ≤ K / P.w ^ 2 * |u - P.x s| := by
      rcases le_total u (P.x s) with h | h
      · rw [abs_sub_comm, abs_sub_comm u, abs_of_nonneg (by linarith : 0 ≤ P.x s - u)]; exact S.dPhi1 mu mx h
      · rw [abs_of_nonneg (by linarith : 0 ≤ u - P.x s)]; exact S.dPhi1 mx mu h
    have q2 : |f0 s (P.n - s : ℕ) D u - f0 s (P.n - s : ℕ) D (P.x s)| ≤ K / P.w * |u - P.x s| := by
      rcases le_total u (P.x s) with h | h
      · rw [abs_sub_comm, abs_sub_comm u, abs_of_nonneg (by linarith : 0 ≤ P.x s - u)]; exact S.dPhi mu mx h
      · rw [abs_of_nonneg (by linarith : 0 ≤ u - P.x s)]; exact S.dPhi mx mu h
    have c1 := mul_le_mul_of_nonneg_left ux (by positivity : 0 ≤ K / P.w ^ 2)
    have c2 := mul_le_mul_of_nonneg_left ux (by positivity : 0 ≤ K / P.w)
    have v1 : |f1 s (P.n - s : ℕ) D (P.x s) + P.Ds s| ≤ K * (P.et * (1 / P.w)) := v1
    have v0 : |f0 s (P.n - s : ℕ) D (P.x s) - P.lm| ≤ K * (P.et * P.h) := v0
    constructor
    · have e : f1 s (P.n - s : ℕ) D u + P.Ds s = (f1 s (P.n - s : ℕ) D (P.x s) + P.Ds s) + (f1 s (P.n - s : ℕ) D u - f1 s (P.n - s : ℕ) D (P.x s)) := by ring
      rw [e]; exact (abs_add_le _ _).trans (add_le_add v1 (q1.trans c1))
    · have e : f0 s (P.n - s : ℕ) D u - P.lm = (f0 s (P.n - s : ℕ) D (P.x s) - P.lm) + (f0 s (P.n - s : ℕ) D u - f0 s (P.n - s : ℕ) D (P.x s)) := by ring
      rw [e]; exact (abs_add_le _ _).trans (add_le_add v0 (q2.trans c2))
  set a := |y - P.x s|
  -- mean values
  have M1 : |P.dp s D y - P.Ds s| ≤ K * (P.et * (1 / P.w)) + K / P.w ^ 2 * (a + 1) := by
    have := S.mvt (f := fun u => f0 s (P.n - s : ℕ) D u + P.Ds s * u) (f' := fun u => f1 s (P.n - s : ℕ) D u + P.Ds s)
      (fun u hu => ((S.d1 u hu).fun_add ((hasDerivAt_id u).const_mul (P.Ds s))).congr_deriv (by simp)) m1 my (fun u hu => (far u hu).1) (by linarith)
    rw [sub_sub_cancel, mul_one, abs_sub_comm] at this
    refine le_trans (le_of_eq ?_) this
    rw [Dat.dp]; congr 1; ring
  set L := Real.log (P.W s D y) - Real.log (P.W s D (y - 1)) with hL
  have M0 : |L - P.lm| ≤ K * (P.et * P.h) + K / P.w * (a + 1) := by
    have := S.mvt (f := fun u => Real.log (P.W s D u) - P.lm * u) (f' := fun u => f0 s (P.n - s : ℕ) D u - P.lm)
      (fun u hu => ((S.dlog hu).fun_sub ((hasDerivAt_id u).const_mul P.lm)).congr_deriv (by simp)) m1 my (fun u hu => (far u hu).2) (by linarith)
    rw [sub_sub_cancel, mul_one] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  have L0 : 0 ≤ L := by
    have : 0 ≤ P.h / K * (y - (y - 1)) := by rw [sub_sub_cancel]; positivity
    linarith
  have L1 : L ≤ K * P.h := by
    have := S.mvt (f := fun u => Real.log (P.W s D u)) (fun u hu => S.dlog hu) m1 my (K := K * P.h) (fun u hu => by
      have hu' : u ∈ Set.Ioo (P.x s - 3 * P.t) (P.x s + P.t / (16 * r)) := ⟨m1.1.trans_le hu.1, hu.2.trans_lt my.2⟩
      have l := S.lo u hu'; have : 0 < P.h / K := by positivity
      rw [abs_of_pos (by linarith)]; exact S.hi u hu') (by linarith)
    rw [sub_sub_cancel, mul_one] at this
    exact (le_abs_self _).trans this
  have rL : P.rq s D y = Real.exp (-L) := by
    rw [hL, neg_sub, Real.exp_sub, Real.exp_log p, Real.exp_log p1]; rfl
  have Kh1 : K * P.h ≤ 1 := by linarith [wf.small]
  have ex : |P.rq s D y - (1 - L)| ≤ L ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := -L) (by rw [abs_neg, abs_of_nonneg L0]; linarith)
    rw [rL]; refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring))); congr 1; ring
  have L2 : L ^ 2 ≤ K ^ 2 * (P.et * P.h) := by
    calc L ^ 2 ≤ (K * P.h) ^ 2 := by gcongr
      _ = K ^ 2 * (P.h * P.h) := by ring
      _ ≤ _ := by gcongr; exact sm.he
  have omr : 1 - P.rq s D y ≤ K * P.h := by
    have := Real.add_one_le_exp (-L); rw [rL]; linarith
  have eh0 : 0 < P.et * P.h := by positivity
  have ew0 : 0 < P.et * (1 / P.w) := by positivity
  have a0 : 0 ≤ a := abs_nonneg _
  refine ⟨d1, ?_, pos, le1, dpb, ?_, ?_, ?_⟩
  · refine (d1.fun_mul (a2.fun_sub (S.d1 _ my))).congr_deriv ?_
    rw [Dat.dp1]; show P.rq s D y * P.dp s D y * P.dp s D y + _ = _; ring
  · rw [abs_mul, abs_of_pos pos]
    calc _ ≤ 1 * ((K / P.w) ^ 2 + K / P.w ^ 2) := by
          refine mul_le_mul le1 ((abs_add_le _ _).trans (add_le_add ?_ dp1b)) (abs_nonneg _) zero_le_one
          rw [abs_pow]; gcongr
      _ = (K ^ 2 + K) / P.w ^ 2 := by field_simp
      _ ≤ _ := by gcongr; nlinarith
  · have e : P.rq s D y * P.dp s D y - P.Ds s = P.rq s D y * (P.dp s D y - P.Ds s) - P.Ds s * (1 - P.rq s D y) := by ring
    obtain ⟨D0, D1, -⟩ := wf.Ds_le
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos pos, abs_of_pos D0, abs_of_nonneg (by linarith : 0 ≤ 1 - P.rq s D y)]
    calc _ ≤ 1 * (K * (P.et * (1 / P.w)) + K / P.w ^ 2 * (a + 1)) + 8 * r * (1 / P.w) * (K * P.et) := by
          gcongr; exact omr.trans (by gcongr; exact sm.he)
      _ = K * (P.et * (1 / P.w)) + K * (1 / P.w ^ 2) + 8 * r * K * (P.et * (1 / P.w)) + K / P.w ^ 2 * a := by ring
      _ ≤ K * (P.et * (1 / P.w)) + K * (P.et * (1 / P.w)) + 8 * r * K * (P.et * (1 / P.w)) + K / P.w ^ 2 * a := by gcongr
      _ = (2 * K + 8 * r * K) * (P.et * (1 / P.w)) + K / P.w ^ 2 * a := by ring
      _ ≤ _ := by gcongr; nlinarith
  · have e : P.rq s D y - (1 - P.lm) = (P.rq s D y - (1 - L)) - (L - P.lm) := by ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add (ex.trans L2) M0).trans ?_)
    calc _ = K ^ 2 * (P.et * P.h) + K * (P.et * P.h) + K * (1 / P.w) + K / P.w * a := by ring
      _ ≤ K ^ 2 * (P.et * P.h) + K * (P.et * P.h) + K * (P.et * P.h) + K / P.w * a := by gcongr; exact sm.iw1
      _ = (2 * K + K ^ 2) * (P.et * P.h) + K / P.w * a := by ring
      _ ≤ _ := by gcongr; nlinarith [mul_pos (by linarith : (0:ℝ) < r) K0]
end Corner
