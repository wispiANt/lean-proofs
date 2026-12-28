module

public import FixedProof.Corner.CalcRowA

@[expose] public section

/-! One row: the drop `l`, the discrepancy and the distance to a full layer. -/
open Finset
namespace Corner
variable {r : ℕ} {K K₂ M C : ℝ} {P : Dat r} {s : ℕ} {D z l : ℝ} {u v : ℕ → ℝ}

theorem WF.F_strict (wf : WF K P s D) : StrictMonoOn (P.F s D) (Set.Icc (P.x s - 6 * P.et * P.t) (P.x s + 6 * P.et * P.t)) := by
  have m : ∀ y ∈ Set.Icc (P.x s - 6 * P.et * P.t) (P.x s + 6 * P.et * P.t), y ∈ Set.Ioo (P.x s - 3 * P.t + P.t + 1) (P.x s + P.t / (16 * r)) :=
    fun y hy => wf.mem y (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy => (wf.S.dlatF (m y hy)).continuousAt.continuousWithinAt) fun y hy => ?_
  have my := m y (interior_subset hy)
  rw [show P.F s D = lat P.t (P.W s D) from rfl, (wf.S.dlatF my).deriv, wf.S.pf_mul my]
  refine sum_pos (fun i hi => ?_) ⟨0, by simp⟩
  have mi := wf.S.mem_l my (Nat.le_of_lt (mem_range.1 hi))
  have := wf.S.lo _ mi
  have : 0 < P.h / K := div_pos wf.S.h0 wf.S.C0
  exact mul_pos (by linarith) (wf.S.pos _ mi)

theorem Nb.slope {m : ℕ} (N : Nb M P m D z) {y y' : ℝ} (hy : |y - z| ≤ 3) (hy' : |y' - z| ≤ 3) :
    |P.F m D y' - P.F m D y - (y' - y) * P.W m D z| ≤ M * P.h * P.W m D z * |y' - y| := by
  have hy := abs_le.1 hy; have hy' := abs_le.1 hy'
  have key : ∀ a ∈ Set.Icc (z - 3) (z + 3), ∀ b ∈ Set.Icc (z - 3) (z + 3), |P.F m D b - P.F m D a - (b - a) * P.W m D z| ≤ M * P.h * P.W m D z * |b - a| := by
    intro a ha b hb
    have := (convex_Icc (z - 3) (z + 3)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => P.F m D y - y * P.W m D z)
      (f' := fun y => P.F1 m D y - P.W m D z) (C := M * P.h * P.W m D z)
      (fun y hy => (((N.dF y (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])).1.fun_sub
        ((hasDerivAt_id y).mul_const _)).congr_deriv (by simp)).hasDerivWithinAt)
      (fun y hy => N.bF1 y (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])) ha hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  exact key y ⟨by linarith, by linarith⟩ y' ⟨by linarith, by linarith⟩

/-- one row together with everything known about its window -/
structure Rw {r : ℕ} (K K₂ M C : ℝ) (P : Dat r) (s : ℕ) (D : ℝ) (u v : ℕ → ℝ) (z l : ℝ) : Prop where
  row : P.Row s D u v z l
  pu : Pro K K₂ P s D u z
  pv : Pro K K₂ P s D v (z - l)
  cu : Cmp K₂ P s D u z
  cv : Cmp K₂ P s D v (z - l)
  nb : Nb M P s D z
  rq : ∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), RqF K C P s D y

/-- `τ = w^(-98)`: all negligible terms -/
noncomputable def Dat.ts (P : Dat r) : ℝ := (P.w ^ 98)⁻¹
/-- `Q + 2 w τ W ≥ 0` -/
noncomputable def Dat.Qp (P : Dat r) (s : ℕ) (D : ℝ) (u : ℕ → ℝ) (z : ℝ) : ℝ := P.Qu s D u z + 2 * P.w * P.ta s D z

theorem WF.Ds_ge (wf : WF K P s D) : 1 / P.w ≤ P.Ds s := by
  obtain ⟨-, -, v0, -⟩ := wf.Ds_le
  have sm := wf.sm; have w0 := sm.w0
  have q0 : (0:ℝ) < 1 / r := by have := sm.r3; positivity
  have v4 : P.v ≤ 1 / 4 := by rw [Dat.v]; nlinarith [sq_nonneg (1 / (r:ℝ) - 1 / 2)]
  have m0 : (0:ℝ) < s := by linarith [wf.m2]
  have a : 1 / (2 * P.w) ≤ 1 / (s:ℝ) := one_div_le_one_div_of_le m0 wf.m3
  have b : 0 ≤ 1 / ((P.n - s : ℕ) : ℝ) := by positivity
  rw [Dat.Ds, le_div_iff₀ v0]
  have e : 1 / (2 * P.w) = 1 / 2 * (1 / P.w) := by field_simp
  have w1 : 0 < 1 / P.w := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- the linear relation between the drop, `Q` and the discrepancy -/
theorem Rw.lin (hK : 1 ≤ K) (hK₂ : 1 ≤ K₂) (hC : 1 ≤ C) (R : Rw K K₂ M C P s D u v z l) :
    |P.F s D (z - l) - P.F s D (z - 1) - P.Ds s * P.Qu s D u z - P.Ee s D u v (fun _ => 1)|
      ≤ K₂ * ((C + 10 * K + 2 * K ^ 2) * (P.et * (1 / P.w))) * P.Qp s D u z + (1 + 16 * r) * P.ta s D z := by
  have wf := R.pu.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0; have et0 := wf.et0; have t6 := wf.t6
  have hz := R.pu.hz
  have hz6 : |z - P.x s| ≤ 6 * P.et * P.t := hz.trans (by linarith)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := wf.kk hz
  have sec := wf.secV (u := u) (v := v) R.row.top hz6 (fun _ => 1)
  simp only [mul_one] at sec
  rw [← R.row.hl, lin_part (P.Ds s)] at sec
  have eF : lat P.t (fun y => P.W s D y) (z - 1) = P.F s D (z - 1) := rfl
  rw [eF] at sec
  have K0 : 0 < K := by linarith
  set k := ⌈z⌉₊ with hk
  have a5' := abs_le.1 a5
  have iw0 : 0 < 1 / P.w := by positivity
  have iw2 : 1 / P.w ^ 2 = 1 / P.w * (1 / P.w) := by field_simp
  have ew0 : 0 < P.et * (1 / P.w) := by positivity
  have far : ∀ X : ℝ, X ≤ 6 * P.et * P.t → K / P.w ^ 2 * X ≤ 6 * K * (P.et * (1 / P.w)) := fun X hX => by
    calc K / P.w ^ 2 * X ≤ K / P.w ^ 2 * (6 * P.et * P.w) := by gcongr; exact hX.trans (by gcongr; exact wf.tw)
      _ = _ := by field_simp
  have key := R.cu.c1 (fun y => P.rq s D y - P.Ds s * y) (fun y => P.rq s D y * P.dp s D y - P.Ds s)
    (fun y => P.rq s D y * (P.dp s D y ^ 2 + P.dp1 s D y)) ((C + 6 * K) * (P.et * (1 / P.w))) (K / P.w ^ 2) (2 * K ^ 2 / P.w ^ 2)
    ((C + 10 * K + 2 * K ^ 2) * (P.et * (1 / P.w))) ((1 + 16 * r) * P.ta s D z) (by positivity) (by positivity) (by positivity)
    (by
      have : K / P.w ^ 2 / P.h ≤ K * (P.et * (1 / P.w)) := by
        rw [div_le_iff₀ h0, div_eq_mul_one_div, iw2]
        calc K * (1 / P.w * (1 / P.w)) ≤ K * (1 / P.w * (P.et * P.h)) := by gcongr; exact sm.iw1
          _ = _ := by ring
      have : 0 ≤ (3 * K + 2 * K ^ 2) * (P.et * (1 / P.w)) := by positivity
      linarith)
    (by
      rw [div_eq_mul_one_div, iw2]
      calc 2 * K ^ 2 * (1 / P.w * (1 / P.w)) ≤ 2 * K ^ 2 * (1 / P.w * (P.et * P.h)) := by gcongr; exact sm.iw1
        _ = 2 * K ^ 2 * (P.et * (1 / P.w)) * P.h := by ring
        _ ≤ _ := by gcongr; linarith)
    (fun y hy => ((R.rq y hy).d1.fun_sub ((hasDerivAt_id y).const_mul (P.Ds s))).congr_deriv (by simp))
    (fun y hy => (R.rq y hy).d2.sub_const _)
    (fun y hy hyk => by
      refine (R.rq y hy).slope.trans ?_
      have : |y - P.x s| ≤ 4 * P.et * P.t + (k - y) := by rw [abs_le]; constructor <;> linarith
      have f := far (4 * P.et * P.t) (by linarith)
      have g : K / P.w ^ 2 * |y - P.x s| ≤ K / P.w ^ 2 * (4 * P.et * P.t + (k - y)) := by gcongr
      linarith)
    (fun y hy hyl => by
      refine (R.rq y hy).slope.trans ?_
      have f := far |y - P.x s| (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
      have : 0 ≤ (4 * K + 2 * K ^ 2) * (P.et * (1 / P.w)) := by positivity
      linarith)
    (fun y hy _ => (R.rq y hy).dd)
    (R.pu.lowg (g := fun j => P.rq s D j - P.Ds s * j) (fun j hj => by
      have hj1 : (j:ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
      have hk6 : |(k:ℝ) - P.x s| ≤ 6 * P.et * P.t := a5.trans (by linarith)
      have q1 := wf.rq_int hk6 hj1
      have q2 := wf.rq_int hk6 (le_refl (k:ℝ))
      obtain ⟨d0, d1, -⟩ := wf.Ds_le
      have ks : (k:ℝ) ≤ 2 * P.w := le_trans (by exact_mod_cast a3) wf.m3
      have : P.Ds s * (k - j) ≤ 16 * r := by
        calc _ ≤ 8 * r * (1 / P.w) * (2 * P.w) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) j]
          _ = _ := by field_simp; ring
      have : 0 ≤ P.Ds s * (k - j) := mul_nonneg d0.le (by linarith)
      rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]) (by positivity))
  rw [Dat.Qp]
  refine le_trans (le_of_eq ?_) key
  rw [Dat.Qu]
  congr 1; linarith

theorem Rw.top_v (R : Rw K K₂ M C P s D u v z l) : ∀ j : ℕ, P.x s + 2 * P.et * P.t < j → v j = 0 := fun j hj =>
  le_antisymm ((R.row.vu j).trans (R.row.top j hj).le) ((R.row.u0 _).trans (R.row.uv j))

theorem Rw.dis0 (R : Rw K K₂ M C P s D u v z l) : ∀ j ∈ range (s + 1), 0 ≤ P.W s D j * (v j - u (j + 1)) := fun j _ => by
  have wf := R.pu.wf; have e0 := wf.et0
  by_cases h : P.x s + 2 * P.et * P.t < j
  · rw [R.top_v j h, R.row.top (j + 1) (by push_cast; linarith)]; simp
  · exact mul_nonneg (wf.Wpos (Nat.cast_nonneg j) (by linarith)).le (by linarith [R.row.uv j])

structure RwB {r : ℕ} (B : ℝ) (P : Dat r) (s : ℕ) (D : ℝ) (u v : ℕ → ℝ) (z l : ℝ) : Prop where
  l0 : 0 ≤ l
  l1 : l ≤ 1 + B * P.ts
  q0 : 0 ≤ P.Qp s D u z
  q1 : P.Qp s D u z ≤ B * P.w * (|1 - l| + P.ts) * P.W s D z
  e0 : 0 ≤ P.Ee s D u v (fun _ => 1)
  e1 : P.Ee s D u v (fun _ => 1) ≤ B * (|1 - l| + P.ts) * P.W s D z
  main : |P.Ds s * P.Qu s D u z + P.Ee s D u v (fun _ => 1) - (1 - l) * P.W s D z| ≤ B * (P.et * |1 - l| + P.ts) * P.W s D z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rowB (r : ℕ) (K K₂ M C : ℝ) (hK : 1 ≤ K) (hK₂ : 1 ≤ K₂) (hM : 1 ≤ M) (hC : 1 ≤ C) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ (P : Dat r) (s : ℕ) (D : ℝ) (u v : ℕ → ℝ) (z l : ℝ), Rw K K₂ M C P s D u v z l → B * P.et ≤ 1 → RwB B P s D u v z l := by
  have K0 : 0 < K := by linarith
  have C0 : 0 < C := by linarith
  have K20 : 0 < K₂ := by linarith
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ, B1 = K₂ * (C + 10 * K + 2 * K ^ 2) := ⟨_, rfl⟩
  have B10 : 0 < B1 := by rw [hB1]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 + 32 * r := ⟨_, rfl⟩
  have G1 : 1 ≤ G := by rw [hG]; linarith
  refine ⟨8 * B1 * G + 8 * G + 4 * M + 8, by nlinarith, fun P s D u v z l R hB => ?_⟩
  have BG : 0 < B1 * G := by positivity
  have wf := R.pu.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0; have et0 := wf.et0
  have b1 : 2 * B1 * P.et ≤ 1 := by nlinarith
  have b2 : 4 * M * P.et ≤ 1 := by nlinarith
  have b3 : 8 * G * P.et ≤ 1 := by nlinarith
  have W0 := R.nb.pos
  have lin := R.lin hK hK₂ hC
  have q0 : 0 ≤ P.Qp s D u z := by
    refine le_trans ?_ R.cu.c2
    obtain ⟨a1, -, -, -, a5, -, -⟩ := wf.kk R.pu.hz
    have p := wf.Wpos (y := (⌈z⌉₊:ℝ)) (Nat.cast_nonneg _) (by have := (abs_le.1 a5).2; linarith)
    have := mul_nonneg (mul_nonneg (by linarith [a1.1] : 0 ≤ z - ((⌈z⌉₊:ℝ) - 1)) (by linarith [a1.2] : 0 ≤ (⌈z⌉₊:ℝ) - z)) p.le
    linarith
  have E0 : 0 ≤ P.Ee s D u v (fun _ => 1) := sum_nonneg fun j hj => by rw [mul_one]; exact R.dis0 j hj
  obtain ⟨d0, d1, -⟩ := wf.Ds_le
  have d2 := wf.Ds_ge
  have ts0 : 0 < P.ts := by rw [Dat.ts]; positivity
  have tsw : P.ts ≤ P.et := by
    have : P.ts ≤ 1 / P.w := by
      rw [Dat.ts, ← one_div]; exact one_div_le_one_div_of_le w0 (le_self_pow₀ sm.w1 (by norm_num))
    exact this.trans (sm.iw1.trans (mul_le_of_le_one_right e0.le (by linarith [sm.h1])))
  have ta : P.ta s D z = P.ts * P.W s D z := rfl
  have ta0 : 0 < P.ta s D z := by rw [ta]; positivity
  have eQ : P.Qu s D u z = P.Qp s D u z - 2 * P.w * P.ta s D z := by rw [Dat.Qp]; ring
  have dw : P.Ds s * (2 * P.w * P.ta s D z) ≤ 16 * r * P.ta s D z := by
    calc _ ≤ 8 * r * (1 / P.w) * (2 * P.w * P.ta s D z) := by gcongr
      _ = _ := by field_simp; ring
  set Q := P.Qp s D u z with hQ
  set E := P.Ee s D u v (fun _ => 1) with hE
  set T := P.ta s D z with hT
  set A := P.W s D z with hA
  have lin1 : |P.F s D (z - l) - P.F s D (z - 1) - P.Ds s * P.Qu s D u z - E| ≤ B1 * P.et * (1 / P.w * Q) + (1 + 16 * r) * T :=
    lin.trans (le_of_eq (by rw [hB1]; ring))
  have half : B1 * P.et * (1 / P.w * Q) ≤ 1 / 2 * (P.Ds s * Q) := by
    have a : 1 / P.w * Q ≤ P.Ds s * Q := mul_le_mul_of_nonneg_right d2 q0
    have b : B1 * P.et ≤ 1 / 2 := by linarith
    have c : 0 ≤ 1 / P.w * Q := by positivity
    calc B1 * P.et * (1 / P.w * Q) ≤ 1 / 2 * (1 / P.w * Q) := mul_le_mul_of_nonneg_right b c
      _ ≤ _ := by linarith
  have DQ : 0 ≤ P.Ds s * Q := by positivity
  have eD : P.Ds s * P.Qu s D u z = P.Ds s * Q - P.Ds s * (2 * P.w * T) := by rw [eQ]; ring
  have dw0 : 0 ≤ P.Ds s * (2 * P.w * T) := by positivity
  have lin2 := abs_le.1 lin1
  have wide := R.pu.hz; have wide2 := R.pv.hz
  have w1 := abs_le.1 wide; have w2 := abs_le.1 wide2
  have mono := wf.F_strict
  have eb := wf.eb
  have l0 : 0 ≤ l := by
    by_contra h
    push_neg at h
    have a : P.F s D z < P.F s D (z - l) := mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [R.row.hz, R.row.hl] at a
    refine absurd a (not_lt.2 (sum_le_sum fun j hj => ?_))
    by_cases hj : P.x s + 2 * P.et * P.t < j
    · rw [R.top_v j hj, R.row.top j hj]
    · exact mul_le_mul_of_nonneg_left (R.row.vu j) (wf.Wpos (Nat.cast_nonneg j) (by linarith)).le
  have Mh : M * P.h ≤ 1 / 4 := by
    have : M * P.h ≤ M * P.et := by gcongr; exact sm.he
    linarith
  have low : P.F s D (z - 1) - P.F s D (z - l) ≤ G * T := by rw [hG]; linarith
  have l1 : l ≤ 1 + 2 * G * P.ts := by
    by_contra h
    push_neg at h
    have g0 : 0 < 2 * G * P.ts := by positivity
    have gs : 2 * G * P.ts ≤ 1 := by
      have : 2 * G * P.ts ≤ 2 * G * P.et := by gcongr
      linarith
    have a : P.F s D (z - l) < P.F s D (z - (1 + 2 * G * P.ts)) := mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have b := R.nb.slope (y := z - (1 + 2 * G * P.ts)) (y' := z - 1) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    have e : z - 1 - (z - (1 + 2 * G * P.ts)) = 2 * G * P.ts := by ring
    rw [e, abs_of_pos g0, ← hA] at b
    have b := (abs_le.1 b).1
    have c : M * P.h * A * (2 * G * P.ts) ≤ 1 / 4 * A * (2 * G * P.ts) := by gcongr
    have : 0 < G * (P.ts * A) := by positivity
    rw [ta] at low
    linarith
  have e3 : |1 - l| ≤ 2 := by
    have : 2 * G * P.ts ≤ 2 * G * P.et := by gcongr
    rw [abs_le]; constructor <;> linarith
  have e3' := abs_le.1 e3
  have slp : |P.F s D (z - l) - P.F s D (z - 1) - (1 - l) * A| ≤ M * P.h * A * |1 - l| := by
    have h := R.nb.slope (y := z - 1) (y' := z - l) (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    have e : z - l - (z - 1) = 1 - l := by ring
    rw [e] at h
    exact h
  set ee := |1 - l| with hee
  have ee0 : 0 ≤ ee := abs_nonneg _
  have eeA : (1 - l) * A ≤ ee * A := by gcongr; exact le_abs_self _
  have MhA : M * P.h * A * ee ≤ M * P.et * (ee * A) := by
    calc _ = M * P.h * (ee * A) := by ring
      _ ≤ _ := by gcongr; exact sm.he
  have MhA' : M * P.et * (ee * A) ≤ 1 / 4 * (ee * A) := by gcongr; linarith
  have slp2 := abs_le.1 slp
  have tot : 1 / 2 * (P.Ds s * Q) + E ≤ 2 * (ee * A) + G * T := by
    have : 0 ≤ ee * A := by positivity
    rw [hG]; linarith
  have Qw : 1 / P.w * Q ≤ 4 * (ee * A) + 2 * G * T := by
    have : 1 / P.w * Q ≤ P.Ds s * Q := by gcongr
    linarith
  have Q1 : Q ≤ P.w * (4 * (ee * A) + 2 * G * T) := by
    have := mul_le_mul_of_nonneg_left Qw w0.le
    have e : P.w * (1 / P.w * Q) = Q := by field_simp
    linarith
  have TA : T = P.ts * A := ta
  have eeA0 : 0 ≤ ee * A := by positivity
  have tA0 : 0 < P.ts * A := by positivity
  refine ⟨l0, l1.trans ?_, q0, Q1.trans ?_, E0, ?_, ?_⟩
  · have : 0 < P.ts * (B1 * G) := by positivity
    have : 0 < P.ts * G := by positivity
    have : 0 < P.ts * M := by positivity
    linarith
  · rw [TA]
    calc P.w * (4 * (ee * A) + 2 * G * (P.ts * A)) ≤ P.w * ((8 * B1 * G + 8 * G + 4 * M + 8) * (ee * A) + (8 * B1 * G + 8 * G + 4 * M + 8) * (P.ts * A)) := by
          gcongr <;> linarith
      _ = _ := by ring
  · have : E ≤ 2 * (ee * A) + G * T := by linarith
    rw [TA] at this
    calc E ≤ (8 * B1 * G + 8 * G + 4 * M + 8) * (ee * A) + (8 * B1 * G + 8 * G + 4 * M + 8) * (P.ts * A) := by
          refine this.trans ?_
          gcongr <;> linarith
      _ = _ := by ring
  · have t1 : B1 * P.et * (1 / P.w * Q) ≤ B1 * P.et * (4 * (ee * A) + 2 * G * T) := by gcongr
    have t2 : B1 * P.et * (2 * G * T) ≤ G * T := by
      have : 0 ≤ G * T := by positivity
      calc _ = 2 * B1 * P.et * (G * T) := by ring
        _ ≤ 1 * (G * T) := by gcongr
        _ = _ := one_mul _
    have x : |P.Ds s * P.Qu s D u z + E - (1 - l) * A| ≤ (4 * B1 + M) * (P.et * (ee * A)) + 2 * G * T := by
      have e : P.Ds s * P.Qu s D u z + E - (1 - l) * A = (P.F s D (z - l) - P.F s D (z - 1) - (1 - l) * A)
          - (P.F s D (z - l) - P.F s D (z - 1) - P.Ds s * P.Qu s D u z - E) := by ring
      rw [e]; refine (abs_sub _ _).trans ((add_le_add slp lin1).trans ?_)
      have : (1 + 16 * r) * T ≤ G * T := by rw [hG]; gcongr; linarith
      linarith
    refine x.trans ?_
    rw [TA]
    have b4 : B1 ≤ B1 * G := le_mul_of_one_le_right B10.le G1
    calc _ = (4 * B1 + M) * (P.et * (ee * A)) + 2 * G * (P.ts * A) := by ring
      _ ≤ (8 * B1 * G + 8 * G + 4 * M + 8) * (P.et * (ee * A)) + (8 * B1 * G + 8 * G + 4 * M + 8) * (P.ts * A) := by
          have a1 : 4 * B1 + M ≤ 8 * B1 * G + 8 * G + 4 * M + 8 := by linarith
          have a2 : 2 * G ≤ 8 * B1 * G + 8 * G + 4 * M + 8 := by linarith
          have p1 : 0 ≤ P.et * (ee * A) := by positivity
          have p2 : 0 ≤ P.ts * A := by positivity
          linarith [mul_le_mul_of_nonneg_right a1 p1, mul_le_mul_of_nonneg_right a2 p2]
      _ = _ := by ring
end Corner
