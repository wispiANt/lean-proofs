module

public import TangentEnclose

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r : ℕ} {a b d w v s e : ℝ} (P : Data r a b d w)

lemma canonical_y (hv : v ∈ Ioo (0:ℝ) 1) (ha : a ≤ v) :
    y P.clock a v = Large.tilt0 r a b v * Q r (coord r a b v)^r := by
  have hd := P.da.le.trans ha
  have hb := P.hb
  rw [y]
  change tau r a b d v * _ = _
  rw [tau,ite_eq_right (not_lt.mpr hd),← (P.toSplit.canonical_eq r hv).2.1,potential,multiplier,(P.coord_eq v).1,div_pow]
  field_simp

include P in
lemma right_weight (hv : v ∈ Ioo (0:ℝ) 1) (ha : a ≤ v) :
    weight r a b d v = a^r/(Large.tilt0 r a b v * Q r (coord r a b v)^r) := by
  have hw := P.wpos hv
  have hh := pow_pos P.ha r
  rw [← P.canonical_y hv ha,P.y_eq hv]
  field_simp

lemma right_rho (hv : v ∈ Ioo (0:ℝ) 1) (ha : a ≤ v) :
    P.rho v = (P.clock.h v/a)^(r-1) *
      (Large.tilt0 r a b v * Q r (coord r a b v)^r) * P.mstar v / (r*(v/b)) := by
  have hav := P.ha
  have hp := hv.1
  have he : (a/v)^r = (a/v)^(r-1)*(a/v) := by
    rw [← pow_succ,Nat.sub_add_cancel (by have := P.rank; omega)]
  rw [rho,← P.canonical_y hv ha,y,he,div_pow,div_pow,div_pow]
  field_simp

lemma relative (hv : v ∈ Ioo (0:ℝ) 1) :
    P.clock.h v/v = 1+((P.clock.h v-v)/b)/(v/b) := by
  have hp := hv.1
  have hb := P.hb
  field_simp
  ring

lemma ramp_gap (hw : w = b*e/r) (hv : coord r a b v = s)
    (ha : a ≤ v) (he : v ≤ a+w) :
    (P.clock.h v-v)/b = (e-s)^2/(2*e*r) ∧ slope a w v = s/e := by
  have hb := P.hb
  have hr := P.rank_pos
  have hh := P.middle ha he
  rw [show P.clock.h v = _ from hh.1,hh.2,← hv,coord,hw]
  constructor <;> field_simp; ring

lemma right_mstar (hv : v ∈ Ioo (0:ℝ) 1) (ha : a ≤ v) :
    let j := slope a w v / (P.clock.h v/v)
    let s := coord r a b v
    let q := Q r s
    P.mstar v = 1+(r*(a/b-1)*(1-q^r*q)+2*s)/(q*D r (a/b) s) +
      (↑(r-1:ℕ):ℝ)*(1-j) + (↑(r-1:ℕ):ℝ)*j*weight r a b d v := by
  intro j s q
  have hv0 := hv.1
  have hh := P.clock.hpos (Ioo_subset_Icc_self hv)
  rw [P.mstar_eq hv,P.right_speed hv ha,
    show v*slope a w v/P.clock.h v = j by unfold j; field_simp,
    Nat.cast_sub (by have := P.rank; omega : 1 ≤ r),Nat.cast_one]
  unfold q s
  ring

end AllColours.Bounded.Data
