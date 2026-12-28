module

public import FixedProof.Corner.DescBRow

@[expose] public section

/-! The numerical conditions `Num` at the end of the descent, from scales. Real numbers only.
`e = w - M`, `ν = n - w`, `N = n - M`, `T = t/r`, `α = 1/r - a`, `β = b - 1/r`. -/
namespace Corner

structure Sc (R w h ε e M N ν T α β x d D k t y : ℝ) : Prop where
  R3 : 3 ≤ R
  h0 : 0 < h
  h1 : h ≤ 1 / 1000
  wh : 1000 ≤ w * h
  tT : t = R * T
  tw : t * (900 * R) ≤ w
  ε0 : 0 < ε
  ε1 : ε ≤ 1 / 1000
  eM : M = w - e
  eN : N = ν + e
  νw : 0.99 * w ≤ ν
  xe : x = M / R - T
  de : d = x + N / R + ν * β
  e1 : ε * w / 2 ≤ e
  e2 : e ≤ 2 * ε * w
  Tα : T = w * α
  α0 : h - ε * h / 100 ≤ α
  α1 : α ≤ 1.01 * h
  β0 : 0.99 * h ≤ β
  β1 : β ≤ h + ε * h / 100
  gp : 1600 * R ≤ ε * (w * h ^ 2)
  y1 : y ≤ w * h / 100
  k0 : x - ε * T / 16 ≤ k
  k1 : k ≤ x + y + 1
  D0 : d ≤ D
  D1 : D ≤ d + ε * w * h / 4
  one : 1000 ≤ ε * w * h
  DN : D ≤ 3 / 4 * N

namespace Sc
variable {R w h ε e M N ν T α β x d D k t y : ℝ} (S : Sc R w h ε e M N ν T α β x d D k t y)
include S

theorem w0 : 0 < w := by
  have := S.wh; have := S.h0
  by_contra hc; push Not at hc
  have := mul_nonpos_of_nonpos_of_nonneg hc S.h0.le
  linarith

theorem w1 : 1000000 ≤ w := by
  have a := S.wh; have b := mul_le_mul_of_nonneg_left S.h1 S.w0.le; linarith

theorem ew : 0 ≤ e ∧ e ≤ w / 500 := by
  have a := S.e1; have b := S.e2; have w0 := S.w0; have := S.ε0
  have c := mul_le_mul_of_nonneg_right S.ε1 w0.le
  have : 0 < ε * w := by positivity
  exact ⟨by linarith, by linarith⟩

/-- `T` against `wh` -/
theorem T1 : 0.98 * (w * h) ≤ T ∧ T ≤ 1.01 * (w * h) := by
  have w0 := S.w0
  have a := mul_le_mul_of_nonneg_left S.α0 w0.le
  have b := mul_le_mul_of_nonneg_left S.α1 w0.le
  have c := mul_le_mul_of_nonneg_right S.ε1 (mul_pos w0 S.h0).le
  rw [S.Tα]; constructor <;> linarith

theorem div_R {z : ℝ} (hz : 0 ≤ z) : 0 ≤ z / R ∧ z / R ≤ z / 3 := by
  have := S.R3
  exact ⟨by positivity, div_le_div_of_nonneg_left hz (by norm_num) this⟩

theorem tR : t ≤ w / R / 900 := by
  have := S.R3; have := S.tw
  rw [div_div, le_div_iff₀ (by positivity)]; linarith

theorem lt_wR : 1000 ≤ w / R := by
  -- from `t ≤ w / (900 R)` and `t = R T ≥ 3 * 980`
  have a := S.tR; have b := S.T1.1; have c := S.wh; have R3 := S.R3
  have : 3 * T ≤ R * T := mul_le_mul_of_nonneg_right R3 (by linarith)
  have := S.tT
  linarith

/-- the inverses -/
theorem i1 : 1 ≤ 8 * R / w * (k - 1 - t) := by
  have w0 := S.w0; have R3 := S.R3
  have hh : w / R / 2 ≤ k - 1 - t := by
    have a := S.k0; have b := S.tR; have c := S.xe; have g := S.ew; have q := S.lt_wR
    have d := S.div_R g.1
    have M1 : M / R = w / R - e / R := by rw [S.eM]; ring
    have e3 : e / R ≤ w / R / 500 := by
      have := div_le_div_of_nonneg_right g.2 (show 0 ≤ R by linarith); rw [div_right_comm] at this; exact this
    have T3 : T ≤ t / 3 := by have := S.T1.1; have := S.wh; rw [S.tT]; nlinarith
    have : ε * T ≤ 1 * T := mul_le_mul_of_nonneg_right (by linarith [S.ε1]) (by linarith [S.T1.1, S.wh])
    linarith
  have := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8 * R / w by positivity)
  have e : 8 * R / w * (w / R / 2) = 4 := by field_simp; norm_num
  linarith

theorem k_hi : k ≤ M / R - 0.96 * (w * h) := by
  have := S.k1; have := S.y1; have := S.T1.1; have := S.wh; have := S.xe; linarith

theorem Mw : 0.99 * w ≤ M ∧ M ≤ w := by
  have g := S.ew; have := S.eM; constructor <;> linarith

theorem i2 : 1 ≤ 8 * R / w * (M - k - 1) := by
  have w0 := S.w0; have R3 := S.R3
  have hh : w / 2 ≤ M - k - 1 := by
    have a := S.k_hi; have b := S.Mw; have c := S.div_R (show 0 ≤ M by linarith); have := S.wh; have := S.w1
    linarith
  have := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8 * R / w by positivity)
  have e : 8 * R / w * (w / 2) = 4 * R := by field_simp; ring
  linarith

/-- lower bound for `D - k` -/
theorem Dk : N / R + 0.95 * (w * h) ≤ D - k := by
  have w0 := S.w0; have h0 := S.h0
  have a := S.D0; have b := S.k1; have c := S.y1; have := S.de; have := S.wh
  have v : 0.99 * w * (0.99 * h) ≤ ν * β := mul_le_mul S.νw S.β0 (by positivity) (by linarith [S.νw])
  linarith

theorem Nw : 0.99 * w ≤ N := by have := S.eN; have := S.νw; have := S.ew; linarith

theorem i3 : 1 ≤ 8 * R / w * (D - k) := by
  have w0 := S.w0; have R3 := S.R3
  have hh : 0.99 * w / R ≤ D - k := by
    have a := S.Dk; have := S.wh; have := div_le_div_of_nonneg_right S.Nw (show 0 ≤ R by linarith); linarith
  have := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8 * R / w by positivity)
  have e : 8 * R / w * (0.99 * w / R) = 7.92 := by field_simp; norm_num
  linarith

theorem i4 : 1 ≤ 8 * R / w * (N - D) := by
  have w0 := S.w0; have R3 := S.R3
  have hh : w / 5 ≤ N - D := by have := S.DN; have := S.Nw; linarith
  have := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8 * R / w by positivity)
  have e : 8 * R / w * (w / 5) = 8 * R / 5 := by field_simp
  linarith

omit S in
/-- `α (1 - β) ≤ (1 - h/2) (1 - α) β` for proportions with a gap `h/2`, `k' = α M'`, `y = β N'` -/
theorem prop_gap {k' M' z N' p h : ℝ} (hM : 0 < M') (hN : 0 < N') (h0 : 0 ≤ h) (hk0 : 0 ≤ k') (_hkM : k' ≤ M') (hz0 : 0 ≤ z) (hzN : z ≤ N')
    (hk : k' ≤ (p - h / 2) * M') (hz : p * N' ≤ z) : k' * (N' - z) ≤ (1 - h / 2) * ((M' - k') * z) := by
  -- `k' N' + (h/2) M' N' ≤ z M'`
  have a := mul_le_mul_of_nonneg_right hk hN.le
  have b := mul_le_mul_of_nonneg_right hz hM.le
  have c : (M' - k') * z ≤ M' * N' := mul_le_mul (by linarith) hzN hz0 hM.le
  have d := mul_le_mul_of_nonneg_left c (show 0 ≤ h / 2 by linarith)
  linarith

theorem hρ : (k + 1) * (N - D + k + 1) ≤ (1 - h / 2) * ((M - k) * (D - k)) := by
  have w0 := S.w0; have h0 := S.h0; have R3 := S.R3
  have a := S.k_hi; have b := S.Mw; have c := S.Nw; have g := S.Dk; have o := S.wh; have w1 := S.w1
  have i := S.div_R (show 0 ≤ M by linarith)
  have iN := S.div_R (show 0 ≤ N by linarith)
  have i1 := S.div_R (show (0:ℝ) ≤ 1 by norm_num)
  have kpos : 0 ≤ k := by
    have := S.i1
    by_contra hc; push Not at hc
    have : 8 * R / w * (k - 1 - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by
      have := S.T1.1; have := S.tT
      have : 0 ≤ R * T := by have : 0 ≤ T := by linarith
                             positivity
      linarith)
    linarith
  have Mh : M * h ≤ w * h := mul_le_mul_of_nonneg_right b.2 h0.le
  have key := prop_gap (k' := k + 1) (M' := M + 1) (z := D - k) (N' := N + 1) (p := 1 / R) (h := h) (by linarith) (by linarith) h0.le
    (by linarith) (by linarith) (by linarith) (by have := S.DN; linarith) (by
      have e : (1 / R - h / 2) * (M + 1) = M / R + 1 / R - M * h / 2 - h / 2 := by ring
      rw [e]; have := S.h1; linarith) (by
      have e : 1 / R * (N + 1) = N / R + 1 / R := by ring
      rw [e]; linarith)
  have e1 : N + 1 - (D - k) = N - D + k + 1 := by ring
  have e2 : M + 1 - (k + 1) = M - k := by ring
  rwa [e1, e2] at key

theorem kpos : 0 ≤ k := by
  have w0 := S.w0; have R3 := S.R3
  have := S.i1
  by_contra hc; push Not at hc
  have : 8 * R / w * (k - 1 - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by
    have := S.T1.1; have := S.tT; have := S.wh
    have : 0 ≤ T := by linarith
    have : 0 ≤ R * T := by positivity
    linarith)
  linarith

/-- the bias -/
theorem Q_bd : 1 / R ≤ (1 + (t - 3 * R) / M) / R ∧ (1 + (t - 3 * R) / M) / R ≤ 1 / 2 := by
  have w0 := S.w0; have R3 := S.R3
  have b := S.Mw
  have M0 : 0 < M := by linarith
  have T3 : 3 ≤ T := by have := S.T1.1; have := S.wh; linarith
  have t3 : 0 ≤ t - 3 * R := by rw [S.tT]; nlinarith
  have q := S.tR
  have wR := S.div_R w0.le
  constructor
  · exact div_le_div_of_nonneg_right (by have : 0 ≤ (t - 3 * R) / M := by positivity
                                         linarith) (by linarith)
  · have : (t - 3 * R) / M ≤ 1 / 2 := by rw [div_le_iff₀ M0]; linarith
    rw [div_le_iff₀ (by linarith)]; linarith

theorem hQ {Q : ℝ} (hQ0 : 1 / R ≤ Q) (hQ1 : Q ≤ 1 / 2) : k * (1 - Q) ≤ (1 - h / 2) * ((M - k + 1) * Q) := by
  have w0 := S.w0; have h0 := S.h0; have R3 := S.R3
  have a := S.k_hi; have b := S.Mw; have o := S.wh
  have i := S.div_R (show 0 ≤ M by linarith)
  have i1 := S.div_R (show (0:ℝ) ≤ 1 by norm_num)
  have Mh : M * h ≤ w * h := mul_le_mul_of_nonneg_right b.2 h0.le
  have key := prop_gap (k' := k) (M' := M + 1) (z := Q) (N' := 1) (p := 1 / R) (h := h) (by linarith) one_pos h0.le
    S.kpos (by linarith) (by linarith) (by linarith) (by
      have e : (1 / R - h / 2) * (M + 1) = M / R + 1 / R - M * h / 2 - h / 2 := by ring
      rw [e]; have := S.h1; linarith) (by linarith)
  have e2 : M + 1 - k = M - k + 1 := by ring
  rwa [e2] at key

/-- **the room between the biases of cube and layer** -/
theorem gap : 25 * (8 * R / w) / h ≤ (1 + (t - 3 * R) / M) / R - (D - k + 1) / (N + 1) := by
  have w0 := S.w0; have h0 := S.h0; have R3 := S.R3; have ε0 := S.ε0
  have b := S.Mw; have c := S.Nw; have g := S.ew
  have M0 : 0 < M := by linarith
  have N1 : 0 < N + 1 := by linarith
  have εh : 0 < ε * h := by positivity
  -- left side
  have l : 25 * (8 * R / w) / h ≤ ε * h / 8 := by
    have e : 25 * (8 * R / w) / h = 200 * R / (w * h) := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have := S.gp
    have e2 : ε * h / 8 * (w * h) = ε * (w * h ^ 2) / 8 := by ring
    rw [e2]; linarith
  -- lower bound for `Q`
  have q : 1 / R + h + 0.45 * (ε * h) ≤ (1 + (t - 3 * R) / M) / R := by
    have q0 : (1 + (t - 3 * R) / M) / R = 1 / R + (T - 3) / M := by rw [S.tT]; field_simp
    rw [q0]
    have : h + 0.45 * (ε * h) ≤ (T - 3) / M := by
      rw [le_div_iff₀ M0]
      have a1 := mul_le_mul_of_nonneg_left S.α0 w0.le
      rw [← S.Tα] at a1
      have a2 := mul_le_mul_of_nonneg_right S.e1 h0.le
      have a3 := mul_le_mul_of_nonneg_left b.2 εh.le
      have a4 : M = w - e := S.eM
      have a5 := S.one
      have a6 : h * M = h * w - e * h := by rw [a4]; ring
      linarith
    linarith
  -- upper bound for the layer
  have u : (D - k + 1) / (N + 1) ≤ 1 / R + h + 0.325 * (ε * h) := by
    rw [div_le_iff₀ N1]
    have a1 := S.D1; have a2 := S.k0; have a3 := S.de; have a4 := S.eN; have a5 := S.one
    have T1 := mul_le_mul_of_nonneg_left S.T1.2 ε0.le
    have ν0 : 0 ≤ ν := by linarith [S.νw]
    have a6 := mul_le_mul_of_nonneg_left S.β1 ν0
    have a7 := mul_le_mul_of_nonneg_right S.e1 h0.le
    have a8 := mul_le_mul_of_nonneg_left S.νw εh.le
    have a9 : 0 ≤ ε * h * e := mul_nonneg εh.le g.1
    have e1 : (1 / R + h + 0.325 * (ε * h)) * (N + 1) = N / R + 1 / R + ν * h + e * h + 0.325 * (ε * h * ν) + 0.325 * (ε * h * e) + h
        + 0.325 * (ε * h) := by rw [a4]; ring
    have := S.div_R (show (0:ℝ) ≤ 1 by norm_num)
    rw [e1]; linarith
  linarith

theorem Ah : 64 * (8 * R / w) ≤ h ^ 2 := by
  have w0 := S.w0
  have : 64 * (8 * R / w) = 512 * R / w := by ring
  rw [this, div_le_iff₀ w0]
  have a := S.gp
  have b : ε * (w * h ^ 2) ≤ 1 / 1000 * (w * h ^ 2) := mul_le_mul_of_nonneg_right S.ε1 (by positivity)
  have := S.R3
  have : 0 < w * h ^ 2 := by have := S.h0; positivity
  linarith

/-- the integer conditions -/
theorem ints : t + 1 < k ∧ k + 2 < M ∧ k + 2 ≤ D ∧ 3 ≤ k := by
  have w0 := S.w0; have R3 := S.R3
  have a := S.k_hi; have b := S.Mw; have c := S.Dk; have o := S.wh; have w1 := S.w1; have q := S.lt_wR
  have i := S.div_R (show 0 ≤ M by linarith)
  have j := S.div_R (show 0 ≤ N by linarith [S.Nw])
  have k1 : t + 1 < k := by
    have := S.i1
    by_contra hc; push Not at hc
    have : 8 * R / w * (k - 1 - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  have : 3 ≤ t := by rw [S.tT]; nlinarith [S.T1.1]
  exact ⟨k1, by linarith, by linarith, by linarith⟩

/-- the rank `k` against the mean of the cube -/
theorem mean : k + 2 ≤ (M + 1) * ((1 + (t - 3 * R) / M) / R) ∧ (M + 1) * ((1 + (t - 3 * R) / M) / R) ≤ 1.5 * (k - 1) := by
  have w0 := S.w0; have R3 := S.R3
  have a := S.k_hi; have b := S.Mw; have o := S.wh; have q := S.lt_wR; have k0 := S.k0; have xe := S.xe
  obtain ⟨Q1, Q2⟩ := S.Q_bd
  have M0 : 0 < M := by linarith
  have T1 := S.T1.1
  have T3 : T ≤ w / R / 2700 := by have := S.tR; have : 3 * T ≤ t := by rw [S.tT]; exact mul_le_mul_of_nonneg_right R3 (by linarith)
                                   linarith
  have MR : 0.99 * (w / R) ≤ M / R := by
    have := div_le_div_of_nonneg_right b.1 (show 0 ≤ R by linarith); rwa [mul_div_assoc] at this
  have eT : ε * T ≤ 1 * T := mul_le_mul_of_nonneg_right (by linarith [S.ε1]) (by linarith)
  have i1 : 0 < 1 / R := by positivity
  have e : (M + 1) * ((1 + (t - 3 * R) / M) / R) = M / R + (T - 3) + (1 + (t - 3 * R) / M) / R := by
    rw [add_mul, one_mul]; congr 1; rw [S.tT]; field_simp
  rw [e]
  constructor <;> linarith

end Sc
end Corner
