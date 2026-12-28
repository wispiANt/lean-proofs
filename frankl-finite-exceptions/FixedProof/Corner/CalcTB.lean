module

public import FixedProof.Corner.CalcTA

@[expose] public section

/-! Lemma 11 (e), part 2: `J = λ 𝒬 + O(η h w |1 - l| W)`, `λ = 2h/v`. -/
open Finset
namespace Corner
variable {r : ℕ} {K K₂ M C B : ℝ} {P : Dat r} {s : ℕ} {D z l : ℝ} {u v : ℕ → ℝ}

set_option maxHeartbeats 1000000 in
/-- the comparison with the lattice ball for `g y = (y - z) - rq y (y - 1 - z)` -/
theorem Rw.cmp_g (hK : 1 ≤ K) (hC : 1 ≤ C) (R : Rw K K₂ M C P s D u v z l) :
    |(∑ j ∈ range (s + 1), P.W s D j * u j * ((j - z) - P.rq s D j * (j - 1 - z))
        - lat P.t (fun y => P.W s D y * ((y - z) - P.rq s D y * (y - 1 - z))) z) - P.lm * P.Qu s D u z|
      ≤ K₂ * ((C + 40 * r * K + 4 * K + 8 * K ^ 2) * (P.et * P.h)) * P.Qp s D u z + 12 * P.w * P.ta s D z := by
  have wf := R.pu.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have w1 := sm.w1; have e0 := sm.e0; have et0 := wf.et0; have t6 := wf.t6
  have eb := wf.eb; have r3 := sm.r3
  have hz := R.pu.hz
  have hz' := abs_le.1 hz
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := wf.kk hz
  have K0 : 0 < K := by linarith
  obtain ⟨lm0, lm1⟩ := wf.lmb
  have lp := lin_part (t := P.t) (z := z) (n := s + 1) (W := P.W s D) (u := u) (g := fun y => (y - z) - P.rq s D y * (y - 1 - z)) P.lm
  beta_reduce at lp
  rw [lp, Dat.Qp]
  have eQ : ∑ j ∈ range (s + 1), P.W s D j * u j * j - lat P.t (fun y => P.W s D y * y) z = P.Qu s D u z := rfl
  rw [eQ, add_sub_cancel_right]
  set k := ⌈z⌉₊ with hk
  have a5' := abs_le.1 a5
  have iw0 : 0 < 1 / P.w := by positivity
  have eh0 : 0 < P.et * P.h := by positivity
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  have r0 : (0:ℝ) < r := by linarith
  have Kw0 : 0 < K / P.w := by positivity
  -- `K / w * (c η t) ≤ 2 c r K η h`
  have etw : K / P.w * (P.et * P.t) ≤ 2 * r * K * (P.et * P.h) := by
    calc K / P.w * (P.et * P.t) ≤ K / P.w * (P.et * (2 * r * P.h * P.w)) := by gcongr; exact wf.thi
      _ = _ := by field_simp
  have Kw1 : K / P.w ≤ K * (P.et * P.h) := by rw [div_eq_mul_one_div]; gcongr; exact sm.iw1
  have Kw2 : K / P.w / P.h ≤ K * (P.et * P.h) := by
    rw [div_le_iff₀ h0, div_eq_mul_one_div]
    calc K * (1 / P.w) ≤ K * (P.et * P.h ^ 2) := by gcongr; exact sm.iw
      _ = _ := by ring
  have ks : (k:ℝ) ≤ 2 * P.w := le_trans (by exact_mod_cast a3) wf.m3
  have rKe : 0 < r * K * (P.et * P.h) := by positivity
  have Ke : 0 < K * (P.et * P.h) := by positivity
  have K2e : 0 < K ^ 2 * (P.et * P.h) := by positivity
  have Ce : 0 < C * (P.et * P.h) := by positivity
  have rd : ∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), |P.rq s D y * P.dp s D y| ≤ K / P.w := fun y hy => by
    have q := R.rq y hy
    rw [abs_mul, abs_of_pos q.pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) q.le1).trans q.dpb
  have g1b : ∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t),
      |1 - (P.rq s D y * P.dp s D y * (y - 1 - z) + P.rq s D y) - P.lm| ≤ C * (P.et * P.h) + K / P.w * (|y - P.x s| + |y - 1 - z|) := fun y hy => by
    have q := R.rq y hy
    have e : 1 - (P.rq s D y * P.dp s D y * (y - 1 - z) + P.rq s D y) - P.lm
        = -(P.rq s D y - (1 - P.lm)) - P.rq s D y * P.dp s D y * (y - 1 - z) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul]
    have := mul_le_mul_of_nonneg_right (rd y hy) (abs_nonneg (y - 1 - z))
    linarith [q.val]
  refine R.cu.c1 (fun y => ((y - z) - P.rq s D y * (y - 1 - z)) - P.lm * y)
    (fun y => 1 - (P.rq s D y * P.dp s D y * (y - 1 - z) + P.rq s D y) - P.lm)
    (fun y => -(P.rq s D y * (P.dp s D y ^ 2 + P.dp1 s D y) * (y - 1 - z) + P.rq s D y * P.dp s D y + P.rq s D y * P.dp s D y))
    ((C + 8 * r * K + K) * (P.et * P.h)) (2 * (K / P.w)) ((8 * K ^ 2 + 2 * K) * (1 / P.w))
    ((C + 40 * r * K + 4 * K + 8 * K ^ 2) * (P.et * P.h)) (12 * P.w * P.ta s D z) (by positivity) (by positivity) (by positivity)
    ?_ ?_ (fun y hy => ?_) (fun y hy => ?_) (fun y hy hyk => ?_) (fun y hy hyl => ?_) (fun y hy hyk => ?_) ?_
  · have : 2 * (K / P.w) / P.h = 2 * (K / P.w / P.h) := by ring
    rw [this]; linarith
  · calc (8 * K ^ 2 + 2 * K) * (1 / P.w) ≤ (8 * K ^ 2 + 2 * K) * (P.et * P.h ^ 2) := by gcongr; exact sm.iw
      _ = (8 * K ^ 2 + 2 * K) * (P.et * P.h) * P.h := by ring
      _ ≤ _ := by
          have : 8 * K ^ 2 + 2 * K ≤ C + 40 * r * K + 4 * K + 8 * K ^ 2 := by nlinarith [mul_pos r0 K0]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this eh0.le) h0.le
  · have q := R.rq y hy
    have i := hasDerivAt_id y
    refine (((i.sub_const z).fun_sub (q.d1.fun_mul ((i.sub_const 1).sub_const z))).fun_sub (i.const_mul P.lm)).congr_deriv ?_
    simp
  · have q := R.rq y hy
    have i := hasDerivAt_id y
    refine ((((q.d2.fun_mul ((i.sub_const 1).sub_const z)).fun_add q.d1).const_sub 1).sub_const P.lm).congr_deriv ?_
    simp only [id]; ring
  · refine (g1b y hy).trans ?_
    have b1 : |y - P.x s| ≤ 4 * (P.et * P.t) + (k - y) := by rw [abs_le]; constructor <;> linarith
    have b2 : |y - 1 - z| ≤ (k - y) + 1 := by rw [abs_le]; constructor <;> linarith [a1.1, a1.2]
    have : K / P.w * (|y - P.x s| + |y - 1 - z|) ≤ K / P.w * (4 * (P.et * P.t) + (k - y) + ((k - y) + 1)) := by gcongr
    linarith
  · refine (g1b y hy).trans ?_
    have b1 : |y - P.x s| ≤ 6 * (P.et * P.t) := by rw [abs_le]; constructor <;> linarith [hy.2]
    have b2 : |y - 1 - z| ≤ 10 * (P.et * P.t) := by rw [abs_le]; constructor <;> linarith [hy.2]
    have : K / P.w * (|y - P.x s| + |y - 1 - z|) ≤ K / P.w * (6 * (P.et * P.t) + 10 * (P.et * P.t)) := by gcongr
    linarith
  · have q := R.rq y hy
    have b2 : |y - 1 - z| ≤ 4 * P.w := by
      have := wf.tw
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, hy.1]
    rw [abs_neg]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ?_ (rd y hy))) (rd y hy)).trans
      (b := 2 * K ^ 2 / P.w ^ 2 * (4 * P.w) + K / P.w + K / P.w) ?_)
    · rw [abs_mul]; exact mul_le_mul q.dd b2 (abs_nonneg _) (by positivity)
    · refine le_of_eq ?_; field_simp; ring
  · refine R.pu.lowg (g := fun j => ((j - z) - P.rq s D j * (j - 1 - z)) - P.lm * j) (fun j hj => ?_) (by positivity)
    have hk6 : |(k:ℝ) - P.x s| ≤ 6 * P.et * P.t := a5.trans (by linarith)
    have hw : K * P.h ≤ 1 / 2 := by linarith [wf.small]
    have one : ∀ i : ℕ, i ≤ k → |((i:ℝ) - z - P.rq s D i * (i - 1 - z)) - P.lm * i| ≤ 6 * P.w := fun i hi => by
      have hi1 : (i:ℝ) ≤ k := by exact_mod_cast hi
      have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
      have q := wf.rq_int hk6 hi1
      have c1 : |(i:ℝ) - z| ≤ 2 * P.w := by rw [abs_le]; constructor <;> linarith [a1.1, a1.2]
      have c2 : |(i:ℝ) - 1 - z| ≤ 3 * P.w := by rw [abs_le]; constructor <;> linarith [a1.1, a1.2]
      have c3 : |P.lm * i| ≤ P.w := by
        rw [abs_of_nonneg (by positivity)]
        calc P.lm * i ≤ 1 / 2 * (2 * P.w) := by gcongr <;> linarith
          _ = _ := by ring
      have c4 : |P.rq s D i * (i - 1 - z)| ≤ 3 * P.w := by
        rw [abs_mul, abs_of_nonneg q.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) q.2).trans c2
      refine (abs_sub _ _).trans ?_
      have := abs_sub ((i:ℝ) - z) (P.rq s D i * (i - 1 - z))
      linarith
    refine (abs_sub _ _).trans ?_
    have := one j (by omega); have := one k le_rfl
    linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **the difference of the first moments** -/
theorem Rw.J_main (hK : 1 ≤ K) (hK₂ : 1 ≤ K₂) (hC : 1 ≤ C) (hB : 1 ≤ B) (R : Rw K K₂ M C P s D u v z l) (RB : RwB B P s D u v z l) :
    |P.Jr s D u v z - P.lm * P.Qu s D u z| ≤
      (K₂ * (C + 40 * r * K + 4 * K + 8 * K ^ 2) * B + 10 * r * B + 16) * (P.et * P.h * (P.w * |1 - l|) + P.w * P.ts) * P.W s D z := by
  have wf := R.pu.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have w1 := sm.w1; have e0 := sm.e0; have et0 := wf.et0
  have r3 := sm.r3
  have W0 := R.nb.pos
  have hz6 : |z - P.x s| ≤ 6 * P.et * P.t := R.pu.hz.trans (by linarith)
  have cg := R.cmp_g hK hC
  have E1 : P.Ee s D u v (fun _ => 1) = ∑ j ∈ range (s + 1), P.W s D j * (v j - u (j + 1)) := by
    rw [Dat.Ee]; exact sum_congr rfl fun j _ => mul_one _
  have ef : |P.Ee s D u v (fun y => y - z)| ≤ 5 * (P.et * P.t) * P.Ee s D u v (fun _ => 1) + 2 * P.w * P.ta s D z := by
    rw [E1]
    exact R.first (a := fun j => v j - u (j + 1)) (fun j => by linarith [R.row.uv j])
      (fun j => by linarith [R.row.u1 j, R.row.u0 (j + 1), R.row.vu j]) (fun j hj => by
        show v j - u (j + 1) = 0
        rw [R.top_v j hj, R.row.top (j + 1) (by push_cast; linarith), sub_zero])
  obtain ⟨T0, T1⟩ := wf.tail_W hz6
  have ta : P.ta s D z = P.ts * P.W s D z := rfl
  have ts0 : 0 < P.ts := by rw [Dat.ts]; positivity
  have tl : |((P.t + 1 : ℕ):ℝ) * P.W s D (z - (P.t + 1 : ℕ))| ≤ 2 * P.w * P.ta s D z := by
    rw [abs_of_pos (by positivity)]
    have : ((P.t + 1 : ℕ):ℝ) ≤ 2 * P.w := by push_cast; linarith [wf.tw]
    gcongr
  rw [R.J_eq]
  set c := ∑ j ∈ range (s + 1), P.W s D j * u j * ((j - z) - P.rq s D j * (j - 1 - z))
        - lat P.t (fun y => P.W s D y * ((y - z) - P.rq s D y * (y - 1 - z))) z
  set E := P.Ee s D u v (fun y => y - z)
  set tt := ((P.t + 1 : ℕ):ℝ) * P.W s D (z - (P.t + 1 : ℕ))
  set A1 := C + 40 * r * K + 4 * K + 8 * K ^ 2 with hA1
  have A10 : 0 < A1 := by positivity
  set ee := |1 - l| with hee
  have ee0 : 0 ≤ ee := abs_nonneg _
  have e : c - E + tt - P.lm * P.Qu s D u z = (c - P.lm * P.Qu s D u z) - E + tt := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add cg ef)) tl).trans ?_)
  have x1 : K₂ * (A1 * (P.et * P.h)) * P.Qp s D u z ≤ K₂ * (A1 * (P.et * P.h)) * (B * P.w * (ee + P.ts) * P.W s D z) := by
    gcongr; exact RB.q1
  have x2 : 5 * (P.et * P.t) * P.Ee s D u v (fun _ => 1) ≤ 5 * (P.et * (2 * r * P.h * P.w)) * (B * (ee + P.ts) * P.W s D z) := by
    have := RB.e0; have := RB.e1
    gcongr; exact wf.thi
  have eh1 : P.et * P.h ≤ 1 := by nlinarith [sm.e2, sm.h1]
  have x3 : (K₂ * A1 * B + 10 * r * B) * (P.et * P.h * (P.w * P.ts)) * P.W s D z ≤ (K₂ * A1 * B + 10 * r * B) * (1 * (P.w * P.ts)) * P.W s D z := by
    gcongr
  have x4 : 0 ≤ P.et * P.h * (P.w * ee) * P.W s D z := by positivity
  rw [ta]
  calc _ ≤ K₂ * (A1 * (P.et * P.h)) * (B * P.w * (ee + P.ts) * P.W s D z) + 12 * P.w * (P.ts * P.W s D z)
        + (5 * (P.et * (2 * r * P.h * P.w)) * (B * (ee + P.ts) * P.W s D z) + 2 * P.w * (P.ts * P.W s D z)) + 2 * P.w * (P.ts * P.W s D z) := by linarith
    _ = (K₂ * A1 * B + 10 * r * B) * (P.et * P.h * (P.w * ee)) * P.W s D z
        + (K₂ * A1 * B + 10 * r * B) * (P.et * P.h * (P.w * P.ts)) * P.W s D z + 16 * (P.w * P.ts) * P.W s D z := by ring
    _ ≤ (K₂ * A1 * B + 10 * r * B) * (P.et * P.h * (P.w * ee)) * P.W s D z + 16 * (P.et * P.h * (P.w * ee) * P.W s D z)
        + (K₂ * A1 * B + 10 * r * B) * (1 * (P.w * P.ts)) * P.W s D z + 16 * (P.w * P.ts) * P.W s D z := by linarith
    _ = _ := by ring
end Corner
