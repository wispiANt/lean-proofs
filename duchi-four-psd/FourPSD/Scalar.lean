module

public import FourPSD.Values
public import FourPSD.Blocks

@[expose] public section

/-! Scalar-weighted Gram matrices and two-by-two block tests. -/
noncomputable section
namespace Four.Cert
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private def vec (P : Path E) (i : Fin 8) : E := v P (ks i)

/-- Form the sum for the two orientations after weighting each Gram matrix. -/
private def mix (P : Path E) (a : Path E → ℝ) (i j : Fin 8) :=
  a P * ⟪vec P i, vec P j⟫ + a P.rev * ⟪vec P.rev i, vec P.rev j⟫

private lemma mix_good (P : Path E) (a : Path E → ℝ) (h : ∀ Q, 0 ≤ a Q) :
    Good (mix P a) :=
  (Good.smul (h P) (Good.gram (vec P))).add (Good.smul (h P.rev) (Good.gram (vec P.rev)))

private lemma mix_add (P : Path E) (a b : Path E → ℝ) (i j : Fin 8) :
    mix P a i j + mix P b i j = mix P (fun Q => a Q + b Q) i j := by unfold mix; ring

private lemma mix_sub (P : Path E) (a b : Path E → ℝ) (i j : Fin 8) :
    mix P a i j - mix P b i j = mix P (fun Q => a Q - b Q) i j := by unfold mix; ring

private lemma mix_mul (P : Path E) (a : Path E → ℝ) (i j : Fin 8) (r : ℝ) :
    r * mix P a i j = mix P (fun Q => r * a Q) i j := by unfold mix; ring

private def wt (k : ℕ) (P : Path E) : ℝ :=
  match k with
  | 0 => 1
  | 1 => ‖P.A*P.A*P.A*P.A‖
  | 2 => ‖P.B*P.B*P.B*P.B‖
  | 3 => ‖P.A*P.A*P.A*P.B‖
  | 4 => ‖P.A*P.A*P.B*P.A‖
  | 5 => ‖P.A*P.A*P.B*P.B‖
  | 6 => ‖P.A*P.B*P.B*P.A‖
  | 7 => ‖P.A*P.B*P.A*P.B‖
  | 8 => ‖P.A*P.A*P.B*P.C‖
  | 9 => ‖P.A*P.A*P.B*P.D‖
  | 10 => ‖P.A*P.B*P.B*P.C‖
  | 11 => ‖P.A*P.B*P.B*P.D‖
  | 12 => ‖P.B*P.A*P.B*P.C‖
  | 13 => ‖P.A*P.B*P.C*P.A‖
  | 14 => P.z
  | _ => 0

private lemma raw_wt (P : Path E) (k : ℕ) (i j : Idx) (hk : k ≤ 14) :
    raw P k i j = wt k P * ⟪v P i, v P j⟫ := by
  interval_cases k
  · exact (one_mul _).symm
  all_goals rfl

private lemma ev_ks (P : Path E) (k : ℕ) (i j : Fin 8) (hk : k ≤ 14) :
    ev (env P) (e k (ks i) (ks j)) = mix P (wt k) i j := by
  rw [ev_e, raw_wt P k _ _ hk, raw_wt P.rev k _ _ hk]
  rfl

private lemma ev_fs (P : Path E) (k : ℕ) (i j : Fin 8) (hk : k ≤ 14) :
    ev (env P) (e k (fs i) (fs j)) = mix P (fun Q => wt k Q.rev) i j := by
  have hf : ∀ t, fs t = flip (ks t) := by intro t; fin_cases t <;> rfl
  rw [ev_e, raw_wt P k _ _ hk, raw_wt P.rev k _ _ hk, hf, hf, v_flip, v_flip,
    v_flip, v_flip, Path.rev_rev, add_comm]
  rfl

private lemma upper {A B C D : E →L[ℝ] E} (ha : A.IsPositive) (hb : B.IsPositive)
    (hc : C.IsPositive) (hd : D.IsPositive) :
    0 ≤ ‖A*A*A*A‖ + ‖B*B*B*B‖ + ‖C*C*C*C‖ + ‖D*D*D*D‖ - 4 * ‖A*B*C*D‖ := by
  rw [pure_norm ha, pure_norm hb, pure_norm hc, pure_norm hd]
  exact sub_nonneg.mpr (word_amgm A B C D)

theorem goodUAAAB (P : Path E) : Good (fun i j => ev (env P) (bUAAAB i j)) := by
  simp (disch := decide) only [bUAAAB, ev_add, ev_sub, ev_mul, ev_ks,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat]
  apply mix_good
  intro Q
  exact upper Q.hA Q.hA Q.hA Q.hB

theorem goodUAABA (P : Path E) : Good (fun i j => ev (env P) (bUAABA i j)) := by
  simp (disch := decide) only [bUAABA, ev_add, ev_sub, ev_mul, ev_ks,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat]
  apply mix_good
  intro Q
  exact upper Q.hA Q.hA Q.hB Q.hA

theorem goodUAABB (P : Path E) : Good (fun i j => ev (env P) (bUAABB i j)) := by
  simp (disch := decide) only [bUAABB, ev_add, ev_sub, ev_mul, ev_ks,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat]
  apply mix_good
  intro Q
  exact upper Q.hA Q.hA Q.hB Q.hB

theorem goodUABBA (P : Path E) : Good (fun i j => ev (env P) (bUABBA i j)) := by
  simp (disch := decide) only [bUABBA, ev_add, ev_sub, ev_mul, ev_ks,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat]
  apply mix_good
  intro Q
  exact upper Q.hA Q.hB Q.hB Q.hA

theorem goodUABAB (P : Path E) : Good (fun i j => ev (env P) (bUABAB i j)) := by
  simp (disch := decide) only [bUABAB, ev_add, ev_sub, ev_mul, ev_ks,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat]
  apply mix_good
  intro Q
  exact upper Q.hA Q.hB Q.hA Q.hB

theorem goodUAABC (P : Path E) : Good (fun i j => ev (env P) (bUAABC i j)) := by
  simp (disch := decide) only [bUAABC, ev_add, ev_sub, ev_mul, ev_ks, ev_fs,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat]
  apply mix_good
  intro Q
  exact upper Q.hA Q.hA Q.hB Q.hC

theorem goodUAABD (P : Path E) : Good (fun i j => ev (env P) (bUAABD i j)) := by
  simp (disch := decide) only [bUAABD, ev_add, ev_sub, ev_mul, ev_ks, ev_fs,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat]
  apply mix_good
  intro Q
  exact upper Q.hA Q.hA Q.hB Q.hD

theorem goodUABBC (P : Path E) : Good (fun i j => ev (env P) (bUABBC i j)) := by
  simp (disch := decide) only [bUABBC, ev_add, ev_sub, ev_mul, ev_ks, ev_fs,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat]
  apply mix_good
  intro Q
  exact upper Q.hA Q.hB Q.hB Q.hC

theorem goodUABBD (P : Path E) : Good (fun i j => ev (env P) (bUABBD i j)) := by
  simp (disch := decide) only [bUABBD, ev_add, ev_sub, ev_mul, ev_ks, ev_fs,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat]
  apply mix_good
  intro Q
  exact upper Q.hA Q.hB Q.hB Q.hD

theorem goodUBABC (P : Path E) : Good (fun i j => ev (env P) (bUBABC i j)) := by
  simp (disch := decide) only [bUBABC, ev_add, ev_sub, ev_mul, ev_ks, ev_fs,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat]
  apply mix_good
  intro Q
  exact upper Q.hB Q.hA Q.hB Q.hC

theorem goodUABCA (P : Path E) : Good (fun i j => ev (env P) (bUABCA i j)) := by
  simp (disch := decide) only [bUABCA, ev_add, ev_sub, ev_mul, ev_ks, ev_fs,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat]
  apply mix_good
  intro Q
  exact upper Q.hA Q.hB Q.hC Q.hA

private lemma mix_block (P : Path E) (a b c : Path E → ℝ)
    (ha : ∀ Q, 0 ≤ a Q) (hc : ∀ Q, 0 ≤ c Q) (hb : ∀ Q, b Q ^ 2 ≤ a Q * c Q) :
    Good (block (mix P a) (mix P b) (mix P c)) := by
  have h (Q : Path E) := Good.R (ha Q) (hc Q) (hb Q) (vec Q)
  convert (h P).add (h P.rev) using 1
  funext i j
  cases i <;> cases j <;> rfl

private lemma ev_block (P : Path E) (a b c : Fin 8 → Fin 8 → Expr) :
    (fun i j => ev (env P) (blk a b c i j)) =
      block (fun i j => ev (env P) (a i j)) (fun i j => ev (env P) (b i j))
        (fun i j => ev (env P) (c i j)) := by
  funext i j
  cases i <;> cases j <;> rfl

theorem goodR (P : Path E) : Good (fun i j => ev (env P) (bR i j)) := by
  unfold bR
  rw [ev_block]
  simp (disch := decide) only [ev_ks, ev_fs]
  apply mix_block
  · exact fun Q => Q.zpos.le
  · exact fun Q => Q.rev.zpos.le
  · intro Q
    change (1 : ℝ)^2 ≤ Q.z * Q.rev.z
    rw [Q.zrev, mul_inv_cancel₀ Q.zpos.ne', one_pow]

theorem goodRAAAB (P : Path E) : Good (fun i j => ev (env P) (bRAAAB i j)) := by
  unfold bRAAAB
  rw [ev_block]
  simp (disch := decide) only [ev_ks]
  apply mix_block
  · exact fun Q => norm_nonneg (Q.A*Q.A*Q.A*Q.B)
  · exact fun Q => norm_nonneg (Q.B*Q.A*Q.B*Q.C)
  · exact fun Q => Q.z1

theorem goodRAABA (P : Path E) : Good (fun i j => ev (env P) (bRAABA i j)) := by
  unfold bRAABA
  rw [ev_block]
  simp (disch := decide) only [ev_ks]
  apply mix_block
  · exact fun Q => norm_nonneg (Q.A*Q.A*Q.B*Q.A)
  · exact fun Q => norm_nonneg (Q.B*Q.A*Q.B*Q.C)
  · exact fun Q => Q.z2

theorem goodRAABC (P : Path E) : Good (fun i j => ev (env P) (bRAABC i j)) := by
  unfold bRAABC
  rw [ev_block]
  simp (disch := decide) only [ev_ks, ev_fs]
  apply mix_block
  · exact fun Q => norm_nonneg (Q.A*Q.A*Q.B*Q.C)
  · exact fun Q => norm_nonneg (Q.D*Q.D*Q.C*Q.B)
  · intro Q
    change (1 : ℝ)^2 ≤ _
    rw [one_pow]
    exact Q.z3

private def slack (P : Path E) := 3708 + (‖P.A*P.A*P.A*P.A‖ + ‖P.B*P.B*P.B*P.B‖ +
    ‖P.C*P.C*P.C*P.C‖ + ‖P.D*P.D*P.D*P.D‖) - 16 * F P.A P.B P.C P.D

private lemma ev_F (P : Path E) : (fun i j => ev (env P) (bF i j)) = mix P slack := by
  simp (disch := decide) only [bF, ev_add, ev_sub, ev_mul, ev_ks, ev_fs,
    mix_add, mix_mul, mix_sub, Int.cast_ofNat, Int.cast_one]
  funext Q
  simp only [wt, mul_one]
  rfl

theorem goodF (P : Path E) : Good (fun i j => ev (env P) (bF i j)) := by
  rw [ev_F]
  exact mix_good P slack fun Q => Q.margin.le

theorem strictF (P : Path E) : 0 < ev (env P) (bF 0 0) := by
  have h := congrFun (congrFun (ev_F P) 0) 0
  rw [h]
  change 0 < slack P * ⟪P.x,P.x⟫ + slack P.rev * ⟪P.y,P.y⟫
  rw [P.xx, P.yy, mul_one, mul_one]
  exact add_pos P.margin P.rev.margin

end Four.Cert
