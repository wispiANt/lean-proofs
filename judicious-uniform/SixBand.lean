module

public import SixBox
public import FiniteBlock

@[expose] public section

/-! Check the price bound of a whole probability cell from a single
free-price ceiling over the corresponding interval of odds. -/
open Set
namespace TwoColours.Six
open Reduced

def bandCurve (v : Fr) :=
  (((Fr.nat 4).mul v).mul ((Fr.nat 1).sub v)).pow 6

/-- The budget increases up to the midpoint, then decreases. A cell
crossing the tangent join may use the curve at its right endpoint. -/
def bandTau (l w : Fr) :=
  if w.le (Fr.frac 12 25) then
    let base := Fr.frac 624 625
    let m := (Fr.frac 24 25).mul (base.pow 5)
    ((base.pow 6).add (m.mul w)).sub (m.mul (Fr.frac 12 25))
  else if w.le (Fr.frac 1 2) then bandCurve w
  else if (Fr.frac 1 2).le l then bandCurve l
  else Fr.nat 1

def bandCheck (l w a b f K R : Fr) : Bool :=
  let one := Fr.nat 1
  !(l.le (Fr.nat 0)) && !(w.le l) && !(one.le w) &&
    (a.mul (one.sub l)).le l && w.le (b.mul (one.sub w)) &&
    ((one.sub f).mul K).le R && f.le one && (f.add (bandTau l w)).le one

private lemma bandCurve_eq {v : Fr} (hv : v.val ≤ 1) :
    (bandCurve v).val = curve v.val := by
  simp only [bandCurve,Fr.vpow,Fr.vmul,Fr.vnat,Nat.cast_one,Nat.cast_ofNat,Fr.vsub,
    max_eq_right (sub_nonneg.mpr hv),curve]

private lemma curve_le {v w : ℝ} (hv : 0 < v) (h : v ≤ w) (hw : w ≤ 1/2) :
    curve v ≤ curve w := by
  have hp : 0 < 1-v := by linarith
  apply pow_le_pow_left₀ (show 0 ≤ 4*v*(1-v) by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-w-v by linarith)]

lemma bandTau_ok {l w : Fr} {v : ℝ} (hw : w.val < 1) (hv : v ∈ Ico l.val w.val)
    (hv0 : 0 < v) : tau v ≤ (bandTau l w).val := by
  have hv1 := hv.2.trans hw
  have hs : 0 < slope := by unfold slope; positivity
  unfold bandTau
  simp only [Fr.vle,Fr.frac,Fr.vdiv,Fr.vnat,Nat.cast_ofNat,Nat.cast_one]
  split
  next h =>
    rw [tau,ite_eq_left (hv.2.trans_le h)]
    simp only [Fr.vsub,Fr.vadd,Fr.vpow,Fr.vmul,Fr.vdiv,Fr.vnat,Nat.cast_ofNat]
    apply le_max_of_le_right
    unfold slope at hs
    linarith only [mul_le_mul_of_nonneg_left hv.2.le hs.le]
  next h =>
    split
    next hw' =>
      rw [bandCurve_eq hw.le]
      rcases lt_or_ge v (12/25) with h'|h'
      · apply le_trans _ (curve_le (by norm_num : (0:ℝ) < 12/25) (le_of_not_ge h) hw')
        rw [tau,ite_eq_left h']
        have he : curve (12/25) = (624/625:ℝ)^6 := by norm_num [curve]
        rw [he]
        exact add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr h'.le))
      rw [tau,ite_eq_right (not_lt.mpr h')]
      exact curve_le hv0 hv.2.le hw'
    split
    next h' =>
      rw [bandCurve_eq (hv.1.trans hv1.le),tau,
        ite_eq_right (show ¬ v < 12/25 by linarith [hv.1])]
      have hq := sub_pos.mpr hv1
      apply pow_le_pow_left₀ (show 0 ≤ 4*v*(1-v) by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hv.1)
        (show 0 ≤ v+l.val-1 by linarith [hv.1])]
    simpa only [Fr.vnat,Nat.cast_one] using
      (tau_mem (show v ∈ Ico (0:ℝ) 1 from ⟨hv0.le,hv1⟩)).2

theorem band_ok {l w a b f K R : Fr} (hc : bandCheck l w a b f K R = true)
    (hp : ∀ ρ ∈ Icc a.val b.val, FreeBound 5 ρ f.val K.val) :
    ∀ v ∈ Ico l.val w.val, 0 < v → Cells.Price 5 (v/(1-v)) (tau v) R.val := by
  intro v hv hv0
  simp only [bandCheck,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    Fr.vle,Fr.vnat,Nat.cast_zero,Nat.cast_one,Fr.vadd,Fr.vsub,Fr.vmul,not_le] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_,hlw⟩,hw⟩,ha⟩,hb⟩,hR⟩,hf⟩,ht⟩ := hc
  rw [max_eq_right (sub_nonneg.mpr (hlw.trans hw).le)] at ha
  rw [max_eq_right (sub_nonneg.mpr hw.le)] at hb
  rw [max_eq_right (sub_nonneg.mpr hf)] at hR
  have hq := sub_pos.mpr (hv.2.trans hw)
  refine ⟨f.val,K.val,f.nn,by linarith [bandTau_ok hw hv hv0],K.nn,hR,
    Or.inl ⟨5,le_rfl,hp _ ⟨(le_div_iff₀ hq).mpr ?_,(div_le_iff₀ hq).mpr ?_⟩⟩⟩
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hv.1 _) a.nn).trans (ha.trans hv.1)
  · exact hv.2.le.trans (hb.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hv.2.le _) b.nn))

private lemma outer_price {v N : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hn : 5 ≤ N)
    (h : 5*v ≤ N*(1-v)) : Cells.Price 5 (v/(1-v)) (tau v) N := by
  have ht := (tau_mem (Ioo_subset_Ico_self hv)).2
  refine ⟨0,N,le_rfl,sub_nonneg.mpr ht,by linarith,by simp,
    Or.inr ⟨N,1,by norm_num; exact hn,?_,le_rfl,by simp,by simp⟩⟩
  rw [Nat.cast_ofNat,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hv.2)]
  exact h

lemma outer {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (h : v ≤ 1/2) :
    Cells.Price 5 (v/(1-v)) (tau v) 5 :=
  outer_price hv le_rfl (by linarith)

lemma outerRight {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (h : v ≤ 13/21) :
    Cells.Price 5 (v/(1-v)) (tau v) (65/8) :=
  outer_price hv (by norm_num) (by linarith)

end TwoColours.Six
