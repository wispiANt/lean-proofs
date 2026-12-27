module

public import TailClock
public import TailEst

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours.Tail
variable {r : ℕ} {L p : ℝ} (hr : 29929 ≤ r) (hl : 173 ≤ L) (he : L^2 = r)
variable (k : Knots r (3/8) (tailE r) L (0.8/L) 0)
include k

lemma beyond (hp : tailE r ≤ p) : k.clock.h p = p := by
  change k.strip.h p = p
  rw [Strip.h,ite_eq_right (not_lt.mpr (k.strip.mid.le.trans hp)),ite_eq_right (not_lt.mpr (show k.strip.E ≤ p from hp))]

include hr hl he in
lemma cap (hp : p ∈ Ioo (0:ℝ) 1) : eta k.clock p ≤ 1/(2*L) := by
  have hL : 0 < L := k.slope
  have ha : eta k.clock p ≤ eta k.clock 0 :=
    k.strip.data.anti ⟨le_rfl,zero_lt_one⟩ ⟨hp.1.le,hp.2⟩ hp.1.le
  refine ha.trans ?_
  change (k.strip.h 0-0)/(1-0) ≤ _
  rw [Strip.h,ite_eq_left k.strip.lo]
  simp only [sub_zero,zero_add,one_mul,div_one]
  exact (delta_bound hr hl he).trans (by field_simp; norm_num)

include hr in
lemma right_x (hp : 1/2 ≤ p) :
    (↑(r-1:ℕ):ℝ)*eta k.clock p ≤ 21/r := by
  rcases lt_or_ge p (tailE r) with h | h
  · change (↑(r-1:ℕ):ℝ)*((k.strip.h p-p)/(1-p)) ≤ _
    rw [Strip.h,show k.strip.F = 3/8 from rfl,show k.strip.E = tailE r from rfl,ite_eq_right (not_lt.mpr (k.half.le.trans hp)),ite_eq_left h]
    change (↑(r-1:ℕ):ℝ)*((ClockData.strip (r-1) (logStrip r (tailE r) L)
      (phi r (0.8/L) 0) p-p)/(1-p)) ≤ _
    rw [ClockData.strip,logStrip,branch,ite_eq_right (not_lt.mpr hp)]
    exact (tailX_bound hr k.join.1 0 ⟨hp,h.le⟩).2
  rw [eta,beyond k h,sub_self,zero_div,mul_zero]
  positivity

include hr hl he in
lemma central (hp : p < 1/2) (hf : phi r (0.8/L) 0 p < 0.64) :
    L^2*(1-2*p)^2 ≤ phi r (0.8/L) 0 p ∧
    (↑(r-1:ℕ):ℝ)*eta k.clock p ≤ 1.001*(81/(4*L^2)+L*(1-2*p)+phi r (0.8/L) 0 p) := by
  have hb : (1-0.8/L)/2 ≤ p := by
    by_contra! h
    rw [phi,ite_eq_left h,zero_mul,add_zero] at hf
    have hs := budget_sq (show (0.8/L)^2 < 1 by nlinarith [k.join.1,k.join.2]) r (by positivity)
    linarith [c_sq hl he]
  have ha := k.f.2.trans_le hb
  constructor
  · rw [he,phi,ite_eq_right (not_lt.mpr hb),
      show 4*p*(1-p) = 1-(1-2*p)^2 by ring]
    exact budget_sq (by nlinarith) _ (by positivity)
  · change (↑(r-1:ℕ):ℝ)*((k.strip.h p-p)/(1-p)) ≤ _
    rw [Strip.h,show k.strip.F = 3/8 from rfl,show k.strip.E = tailE r from rfl,ite_eq_right (not_lt.mpr ha.le),ite_eq_left (hp.trans k.e.1),he]
    exact (strip_x hr hl he ⟨ha.le,hp⟩).2

include hl he in
lemma left_budget (hp : p < 1/2) : 1/2 ≤ k.clock.τ p := by
  change 1/2 ≤ exp (-phi r (0.8/L) 0 p)
  rw [← log_le_iff_le_exp (by norm_num),one_div,log_inv]
  linarith [phi_cap hl he hp.le,log_two_gt_d9]

end TwoColours.Tail
