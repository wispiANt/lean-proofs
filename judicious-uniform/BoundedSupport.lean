module

public import NormalizedCells

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r k i : ℕ} {a b d w v p : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

lemma no_extra (hv : v ≤ a) (j : ℕ) (p : ℝ) : P.extra R j p v = 0 := by
  simp [extra,(P.left hv).2]

lemma early_left (hv : v < P.z) (k i : ℕ) (p : ℝ) : P.early R k i p v = 0 := by
  have h := ((hv.trans P.zd).trans P.da).le
  simp [early,P.no_extra R h,ord,A,ratio,potential,multiplier,rates,H,hv,signed,dY]

lemma late_left (hp : p < P.z) (k i : ℕ) : P.late R k i p = 0 := by
  simp [late,ell,ratio,potential,multiplier,rates,H,hp]

lemma eta_zero (hv : a+w ≤ v) : eta P.clock v = 0 := by
  simp [eta,show P.clock.h v = v from (P.right hv).1]

lemma late_right (hp : a+w ≤ p) (hk : 1 ≤ k) (i : ℕ) : P.late R k i p = 0 := by
  simp [late,ell,P.eta_zero hp,zero_pow (by omega : k+i ≠ 0)]

lemma ord_right (hv : a+w ≤ v) (j : ℕ) : P.ord j v = 0 := by
  simp [ord,P.eta_zero hv,(P.right hv).2,primitive]

lemma early_right (hv : a+w ≤ v) (h : v ≤ p) (hi : 2 ≤ k+i) :
    P.early R k i p v = 0 := by
  simp [early,P.ord_right hv,extra,future,P.eta_zero (hv.trans h),
    zero_pow (by omega : k+i-1 ≠ 0)]

lemma fee_one {j : ℕ} (hj : j ≤ 1) (hv : a ≤ v) (hv1 : v ≤ 1) : P.fee R j p v = 1 := by
  have h : (1-P.clock.h v)^(r-1-j) ≤ (1-P.clock.h a)^(r-1-j) := by
    have hz : 0 ≤ 1-P.clock.h v := sub_nonneg.mpr
      ((P.hm hv1).trans_eq (P.right P.endpt.le).1)
    exact pow_le_pow_left₀ hz (sub_le_sub_left (P.hm hv) _) _
  simp [fee,rates,hj,not_lt.mpr h]

lemma future_right (hv : v ∈ Ioo (0:ℝ) 1) (ha : a ≤ v) (hp : p ∈ Ioo (0:ℝ) 1)
    (h : v ≤ p) (j : ℕ) :
    P.future j p v = Large.tilt0 r a b p / Large.tilt0 r a b v *
      ((1-p)/(1-v))^(j+1)*eta P.clock p^j := by
  have hd := P.da.le.trans ha
  have he : y P.clock a v = potential r b (Large.tilt0 r a b) v := by
    rw [y,(P.toSplit.canonical_eq r hv).2.1]
    change tau r a b d v * _ = _
    rw [tau,ite_eq_right (not_lt.mpr hd)]
  have hq := sub_pos.mpr hv.2
  have hb := P.hb
  have hh := zero_lt_one.trans_le (P.toSplit.tilt_ge r hv ha)
  rw [future,P.hcanonical hp (hd.trans h),he,potential,multiplier,div_pow]
  field_simp

lemma early_zero_tail (hv : v ∈ Ioo (0:ℝ) 1) (he : a+w ≤ v)
    (hp : p ∈ Ioo (0:ℝ) 1) (h : v ≤ p) :
    P.early R 1 0 p v = P.pref v *
      (Large.tilt0 r a b p / Large.tilt0 r a b v * ((1-p)/(1-v))) := by
  have ha : a ≤ v := by linarith [P.wp]
  simp [early,extra,P.ord_right he,P.eta_zero he,(P.right he).2,
    P.fee_one R (by decide : 0 ≤ 1) ha hv.2.le,P.future_right hv ha hp h,mult]

end AllColours.Bounded.Data
