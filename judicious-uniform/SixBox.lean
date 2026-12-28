module

public import SixLocal

@[expose] public section

open Set
noncomputable section
namespace TwoColours.Six

def slope : ℝ := 24/25*(624/625)^5
def line (v : ℝ) := (624/625:ℝ)^6 + slope*(v-12/25)
def curve (v : ℝ) := (4*v*(1-v))^6

structure Upper (v h d A B C : ℝ) : Prop where
  pos : 0 < growth v h d
  a : a6 v ≤ A
  b : b6 v h (growth v h d) ≤ B
  c : c6 v h (growth v h d) ≤ C

variable {l w u t d hi v h : ℝ}

def leftA (l w : ℝ) := min 1 (curve w / line l)
def leftG (l w u t d : ℝ) := (1-w)*(6*u-(w*slope*t/line l+5*w*d))
def rightG (l u d : ℝ) := 6*u-5*(1-l)*d

lemma left_upper (hl : 0 ≤ l) (hw : w ≤ 12/25)
    (hu : 0 < u) (hd : 0 < d) (hi' : hi ≤ 1/4)
    (hv : v ∈ Ico l w) (hv0 : 0 < v) (hh : h ∈ Icc u t) (hy : y v h ≤ hi)
    (hg : 0 < leftG l w u t d) :
    Upper v h d (leftA l w) (leftA l w*w/leftG l w u t d)
      (leftA l w*max w (t/(3*(1-hi)))/(u*leftG l w u t d)) := by
  have hcut := hv.2.trans_le hw
  have hcut' := hv.1.trans_lt hcut
  have hv1 : v < 1 := by linarith
  have hw1 : w < 1 := by linarith
  have hw0 := hv0.trans hv.2
  have hq := sub_pos.mpr hv1
  have hwq := sub_pos.mpr hw1
  have hh0 := hu.trans_le hh.1
  have ht := hh0.trans_le hh.2
  have hs : 0 < slope := by unfold slope; positivity
  have htl : tau l = line l := ite_eq_left hcut'
  have htv : tau v = line v := ite_eq_left hcut
  have htl0 : 0 < line l :=
    (tau_mem (show l ∈ Ico (0:ℝ) 1 from ⟨hl,hv.1.trans_lt hv1⟩)).1.trans_eq htl
  have hline : line l ≤ line v := by unfold line; gcongr; exact hv.1
  have ha0 : 0 ≤ a6 v := by rw [a6,htv]; have := htl0.trans_le hline; positivity
  have ha : a6 v ≤ leftA l w := by
    unfold a6
    refine le_min ((div_le_one (tau_mem ⟨hv0.le,hv1⟩).1).mpr (tau_budget ⟨hv0.le,hv1⟩)) ?_
    rw [htv]
    have hc : 4*v*(1-v) ≤ 4*w*(1-w) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv.2.le) (show 0 ≤ 1-w-v by linarith)]
    unfold curve
    gcongr
  have hg' : leftG l w u t d ≤ h*(1-v)*growth v h d := by
    let z := 6*u-(w*slope*t/line l+5*w*d)
    have hz : 0 < z := pos_of_mul_pos_right (show 0 < (1-w)*z from hg) hwq.le
    have he : h*(1-v)*growth v h d = (1-v)*(6*h-(v*slope*h/line v+5*v*d)) := by
      have hp := htl0.trans_le hline
      rw [growth,dt,ite_eq_left hcut,htv]
      unfold slope
      field_simp
      ring
    rw [he]
    apply (mul_le_mul_of_nonneg_right (sub_le_sub_left hv.2.le 1) hz.le).trans
    apply mul_le_mul_of_nonneg_left _ hq.le
    unfold z
    gcongr <;> first | exact hh.1 | exact hh.2 | exact hv.2.le
  have hm := pos_of_mul_pos_right (hg.trans_le hg') (show 0 ≤ h*(1-v) by positivity)
  refine ⟨hm,ha,?_,?_⟩
  · unfold b6
    exact div_le_div₀ (mul_nonneg (ha0.trans ha) hw0.le) (mul_le_mul ha hv.2.le hv0.le (ha0.trans ha))
      hg hg'
  unfold c6
  have hmax : max v (h/(3*(1-y v h))) ≤ max w (t/(3*(1-hi))) := by
    have := sub_pos.mpr (show hi < 1 by linarith)
    refine max_le_max hv.2.le ?_
    gcongr; exact hh.2
  have hden : u*leftG l w u t d ≤ h^2*(1-v)*growth v h d := by
    rw [show h^2*(1-v)*growth v h d = h*(h*(1-v)*growth v h d) by ring]
    exact mul_le_mul hh.1 hg' hg.le hh0.le
  refine div_le_div₀ ?_ (mul_le_mul ha hmax (le_max_of_le_left hv0.le) (ha0.trans ha))
    (mul_pos hu hg) hden
  exact mul_nonneg (ha0.trans ha) (le_max_of_le_left hw0.le)

lemma right_upper (hl : 12/25 ≤ l) (hw : w < 1)
    (hu : 0 < u) (hd : 0 < d) (hi' : hi ≤ 1/4)
    (hv : v ∈ Ico l w) (hh : h ∈ Icc u t) (hy : y v h ≤ hi)
    (hg : 0 < rightG l u d) :
    Upper v h d 1 (1/rightG l u d) (1/(u*rightG l u d)) := by
  have hv0 : 0 < v := by linarith [hv.1]
  have hv1 := hv.2.trans hw
  have hq := sub_pos.mpr hv1
  have hh0 := hu.trans_le hh.1
  have hv' := hl.trans hv.1
  have htg : tau v = (4*v*(1-v))^6 := ite_eq_right (not_lt.mpr hv')
  have ha : a6 v = 1 := by rw [a6,htg,div_self (by positivity)]
  have he : h*(1-v)*growth v h d = v*(6*h-5*(1-v)*d) := by
    rw [growth,dt,ite_eq_right (not_lt.mpr hv'),htg]
    field_simp
    ring
  have hge : rightG l u d ≤ 6*h-5*(1-v)*d := by
    unfold rightG
    gcongr <;> first | exact hh.1 | exact hv.1
  have hpos := hg.trans_le hge
  have hm := pos_of_mul_pos_right ((mul_pos hv0 hpos).trans_eq he.symm)
    (show 0 ≤ h*(1-v) by positivity)
  have hy' := hy.trans hi'
  have hh1 : h ≤ 1 := by
    rw [y,div_le_iff₀ hq] at hy'
    linarith
  have hx : h/(3*(1-y v h)) ≤ v := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hy' hv0.le]
  refine ⟨hm,ha.le,?_,?_⟩
  · rw [b6,ha,he,mul_comm v,mul_div_mul_right _ _ hv0.ne']
    exact one_div_le_one_div_of_le hg hge
  rw [c6,ha,max_eq_left hx,
    show h^2*(1-v)*growth v h d = h*(h*(1-v)*growth v h d) by ring,
    he,mul_left_comm,mul_comm v, mul_div_mul_right _ _ hv0.ne']
  exact one_div_le_one_div_of_le (mul_pos hu hg) (mul_le_mul hh.1 hge hg.le hh0.le)

end TwoColours.Six
