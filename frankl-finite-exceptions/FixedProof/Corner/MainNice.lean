module

public import FixedProof.Corner.MainLow
public import FixedProof.Corner.MainGb

@[expose] public section

/-! Numerical facts in one record, for a small number `δ`. -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

structure Nice (δ : ℝ) (P : Dat r) : Prop where
  d0 : 0 < δ
  d1 : δ ≤ 1 / 100
  h0 : 0 < P.h
  et0 : 0 < P.et
  et1 : P.et ≤ δ
  sg0 : 0 < P.sg
  hs : P.h ≤ P.sg
  se : P.sg ≤ δ * P.et
  see : P.sg ≤ δ * P.ep
  epe : P.ep ≤ δ * P.et
  ep0 : 0 < P.ep
  hle : P.h ≤ δ
  /-- `1/δ ≤ h η t` -/
  het : 1 ≤ δ * (P.h * P.et * P.t)
  /-- `1/δ ≤ h σ t` -/
  hst : 1 ≤ δ * (P.h * P.sg * P.t)
  wh2 : 1 ≤ δ * (P.w * P.h ^ 2)
  /-- `1/h ≤ δ σ w` -/
  wsh : 1 ≤ δ * (P.sg * P.w * P.h)
  sw : 1 ≤ δ * (P.sg * P.w)
  st : 1 ≤ δ * (P.sg * P.t)
  w1 : 1 ≤ δ * P.w
  w0 : 0 < P.w
  tw : P.t ≤ P.w
  t1 : 1 ≤ δ * P.t
  a1 : (1 - δ) * P.h ≤ 1 / r - P.a
  a2 : 1 / r - P.a ≤ (1 + δ) * P.h
  b1 : (1 - δ) * P.h ≤ P.b - 1 / r
  b2 : P.b - 1 / r ≤ (1 + δ) * P.h
  L1 : (1 - δ) * (2 * P.h / P.v) ≤ P.L
  L2 : P.L ≤ (1 + δ) * (2 * P.h / P.v)
  t2 : (1 - δ) * (P.w * P.h) ≤ P.t / r
  t3 : P.t / r ≤ (1 + δ) * (P.w * P.h)
  wn : P.w ≤ (1 / 2 + δ) * P.n
  nw : (1 - δ) * P.w ≤ P.n - P.w
  chi0 : 0 < P.chi

theorem nice (r : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) : Ev r (Nice δ) := by
  by_cases hr : 3 ≤ r
  swap
  · exact Ev.of fun P => absurd P.r3 hr
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hd : 0 < δ / (4 * r) := by positivity
  refine (((near_vals r hδ).and (ev_et r (δ := δ / (4 * r)) hd)).and (ev_t r (1 / δ))).imp fun P ⟨⟨h1, h2⟩, ht⟩ => ?_
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨L1, L2⟩, hle, ⟨t2, t3⟩, wn, nw, -, -, w1⟩ := h1
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := h2
  have hh := P.h0
  have hhs := P.sg_h
  have hr0 := P.r0
  have w0 := P.w0
  have t0 := P.t0
  have ep0 : 0 < P.ep := lt_of_lt_of_le s0 s1
  have et0 : 0 < P.et := lt_of_lt_of_le ep0 s2
  have dr : δ / (4 * r) ≤ δ := div_le_self hδ.le (by linarith)
  have et1 : P.et ≤ δ := s3.trans dr
  have epe : P.ep ≤ δ * P.et := by rw [← s5, sq]; gcongr
  have see : P.sg ≤ δ * P.ep := by rw [← s4, sq]; exact mul_le_mul_of_nonneg_right (s2.trans et1) ep0.le
  have se : P.sg ≤ δ * P.et := see.trans (mul_le_mul_of_nonneg_left s2 hδ.le)
  have sgs : 4 * r * P.sg ≤ δ := by
    have : P.sg ≤ δ / (4 * r) := (s1.trans s2).trans s3
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  -- `t h ≥ 1 / σ²`
  have th : 1 ≤ P.sg ^ 2 * (P.t * P.h) := by
    refine le_trans ?_ P.log_le
    rw [Real.le_log_iff_exp_le t0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans P.t3'
  have sg1 : P.sg ≤ δ := (s1.trans s2).trans et1
  have hst : 1 ≤ δ * (P.h * P.sg * P.t) := by
    have e : P.sg ^ 2 * (P.t * P.h) = P.sg * (P.h * P.sg * P.t) := by ring
    rw [e] at th
    exact th.trans (mul_le_mul_of_nonneg_right sg1 (by positivity))
  have hes : P.sg ≤ P.et := s1.trans s2
  have h1 : P.h ≤ 1 := by linarith
  have wsh : 1 ≤ δ * (P.sg * P.w * P.h) := by
    have := mul_le_mul_of_nonneg_left P.tw (show 0 ≤ δ * (P.h * P.sg) by positivity)
    linarith
  have hsw : δ * (P.sg * P.w * P.h) ≤ δ * (P.sg * P.w) := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ * (P.sg * P.w) by positivity)
    linarith
  refine ⟨hδ, hδ1, hh, et0, et1, s0, hhs, se, see, epe, ep0, hle, ?_, hst, ?_, wsh, wsh.trans hsw, ?_, w1, w0, P.tw, ?_,
    a1, a2, b1, b2, L1, L2, t2, t3, wn, nw, by unfold Dat.chi; positivity⟩
  · refine hst.trans ?_
    have := mul_le_mul_of_nonneg_left hes (show 0 ≤ δ * (P.h * P.t) by positivity)
    linarith
  · have e1 : P.t / r * (r * P.h) = P.t * P.h := by field_simp
    have h2 : P.t * P.h ≤ 2 * r * (P.w * P.h ^ 2) := by
      have h3 : P.t / r ≤ 2 * (P.w * P.h) :=
        t3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ r * P.h by positivity)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ P.sg ^ 2 by positivity)
    have h4 : P.sg ^ 2 ≤ P.sg := by rw [sq]; exact mul_le_of_le_one_left s0.le (by linarith)
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2 * r * (P.w * P.h ^ 2) by positivity)
    have h6 := mul_le_mul_of_nonneg_right sgs (show 0 ≤ P.w * P.h ^ 2 by positivity)
    have h7 : 0 ≤ r * P.sg * (P.w * P.h ^ 2) := by positivity
    linarith
  · refine hst.trans ?_
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ * (P.sg * P.t) by positivity)
    linarith
  · rwa [div_le_iff₀ hδ, mul_comm] at ht

namespace Nice
variable {δ : ℝ} {P : Dat r} (N : Nice δ P)
include N

theorem v1 : 0 < P.v ∧ P.v ≤ 1 / 4 := by
  have hr := P.r3'
  have h1 : 1 / (r:ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr
  have h2 : 0 < 1 / (r:ℝ) := by have := P.r0; positivity
  unfold Dat.v
  generalize 1 / (r:ℝ) = q at h1 h2
  constructor <;> nlinarith

theorem vr : 1 / (4 * r) ≤ P.v := by
  have hr := P.r3'
  have hr0 := P.r0
  have h1 : 1 / (r:ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr
  have h2 : 0 < 1 / (r:ℝ) := by positivity
  have e : 1 / (4 * (r:ℝ)) = 1 / r / 4 := by field_simp
  unfold Dat.v
  rw [e]
  generalize 1 / (r:ℝ) = q at h1 h2
  nlinarith

theorem L_ge : 4 * P.h ≤ P.L := by
  obtain ⟨v0, v1⟩ := N.v1
  have h1 : 8 * P.h ≤ 2 * P.h / P.v := by rw [le_div_iff₀ v0]; nlinarith [N.h0]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - δ by linarith [N.d1])
  have := mul_le_mul_of_nonneg_right N.d1 N.h0.le
  linarith [N.L1, N.h0]

theorem L_le : P.L ≤ 9 * r * P.h := by
  obtain ⟨v0, v1⟩ := N.v1
  have hr0 := P.r0
  have h1 : 2 * P.h / P.v ≤ 8 * r * P.h := by
    rw [div_le_iff₀ v0]
    have := mul_le_mul_of_nonneg_left N.vr (show 0 ≤ 8 * r * P.h by have := N.h0; positivity)
    have e : 8 * r * P.h * (1 / (4 * r)) = 2 * P.h := by field_simp; ring
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + δ by linarith [N.d0])
  have h3 : δ * (8 * r * P.h) ≤ 1 / 100 * (8 * r * P.h) := by have := N.h0; gcongr; exact N.d1
  have : 0 < r * P.h := mul_pos hr0 N.h0
  linarith [N.L2]

theorem L0 : 0 < P.L := by linarith [N.L_ge, N.h0]

theorem w100 : 100 ≤ P.w := by
  have h1 := N.w1
  have := mul_le_mul_of_nonneg_right N.d1 N.w0.le
  linarith

/-- powers of `1/w` -/
theorem chi_pos : 0 < P.chi := N.chi0

theorem chi_le (k : ℕ) (hk : k ≤ 60) : P.chi ≤ (P.w ^ k)⁻¹ := by
  unfold Dat.chi
  have := N.w100
  exact inv_anti₀ (pow_pos N.w0 k) (pow_le_pow_right₀ (by linarith) hk)

theorem hw : 1 ≤ δ * (P.w * P.h) := by
  refine N.wh2.trans ?_
  have : P.w * P.h ^ 2 ≤ P.w * P.h := by
    have := N.h0; have := N.w0
    have h1 : P.h ≤ 1 := by linarith [N.hle, N.d1]
    calc _ = P.w * P.h * P.h := by ring
      _ ≤ P.w * P.h * 1 := by gcongr
      _ = _ := mul_one _
  exact mul_le_mul_of_nonneg_left this N.d0.le

/-- `1/w ≤ δ h²` -/
theorem inv_w : 1 / P.w ≤ δ * P.h ^ 2 := by
  rw [div_le_iff₀ N.w0]; linarith [N.wh2]

theorem inv_w' : 1 / P.w ≤ δ * P.h := by
  refine N.inv_w.trans (mul_le_mul_of_nonneg_left ?_ N.d0.le)
  have := N.h0
  rw [sq]; exact mul_le_of_le_one_left this.le (by linarith [N.hle, N.d1])

theorem chi_w (k : ℕ) (hk : k ≤ 59) : P.chi ≤ 1 / P.w * (P.w ^ k)⁻¹ := by
  refine (N.chi_le (k + 1) (by omega)).trans (le_of_eq ?_)
  rw [pow_succ, mul_inv]; ring

theorem chi1 : P.chi ≤ 1 / 100 := by
  refine (N.chi_le 1 (by norm_num)).trans ?_
  rw [pow_one]
  exact (inv_anti₀ (by norm_num) N.w100).trans (by norm_num)

theorem et_t : 1 ≤ δ * (P.et * P.t) := by
  refine N.st.trans ?_
  have hp := P.t0
  have := mul_le_mul_of_nonneg_right (N.see.trans ((mul_le_of_le_one_left N.ep0.le (by linarith [N.d1])).trans
    (N.epe.trans (mul_le_of_le_one_left N.et0.le (by linarith [N.d1]))))) (show 0 ≤ δ * P.t by have := N.d0; positivity)
  linarith

theorem et_w : 1 ≤ δ * (P.et * P.w) := by
  refine N.et_t.trans ?_
  have := mul_le_mul_of_nonneg_left N.tw (show 0 ≤ δ * P.et by have := N.d0; have := N.et0; positivity)
  linarith

end Nice
end Corner
