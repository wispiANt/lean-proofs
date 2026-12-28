module

public import TailUniform
public import TailDecay

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours.Tail
open Entropy
variable {r : ℕ} {L p : ℝ} (hr : 29929 ≤ r) (hl : 173 ≤ L) (he : L^2 = r)
variable (k : Knots r (3/8) (tailE r) L (0.8/L) 0)
include hr hl he k

lemma left_x (hp : p < 1/2) :
    x k.clock p ≤ 1.001*(L*(1-2*max p (3/8))+0.642) := by
  let v := max p (3/8)
  have hv : v ∈ Ico (3/8:ℝ) (1/2) := ⟨le_max_right _ _,max_lt hp (by norm_num)⟩
  have ha : eta k.clock p = initial r v (tailE r) L (0.8/L) 0 := by
    change (k.strip.h p-p)/(1-p) = _
    rw [Strip.h,show k.strip.F = 3/8 from rfl,show k.strip.E = tailE r from rfl]
    unfold v
    rcases lt_or_ge p (3/8) with h|h
    · rw [ite_eq_left h,max_eq_right h.le,add_sub_cancel_left,
        mul_div_cancel_left₀ _ (by linarith : 1-p ≠ 0)]
      rfl
    rw [ite_eq_right (not_lt.mpr h),ite_eq_left (hp.trans k.e.1),max_eq_left h]
    rfl
  rw [x,ha]
  apply (strip_x hr hl he hv).2.trans
  have hr' : (29929:ℝ) ≤ r := by exact_mod_cast hr
  have hz : 81/(4*(r:ℝ)) ≤ 0.001 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  change _ ≤ 1.001*(L*(1-2*v)+0.642)
  linarith [phi_cap hl he hv.2.le]

lemma left_rate (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    clockRate k.clock p * x k.clock p ≤ 0.357*(L+1) ∧
    (clockRate k.clock p ≤ 1.12 ∨
      (clockRate k.clock p * (x k.clock p)^2 ≤ 2.90 ∧ x k.clock p ≤ 1.45)) := by
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hp.1,by linarith [hp.2]⟩
  have ht : k.clock.τ p = exp (-phi r (0.8/L) 0 p) := rfl
  have hx := left_x hr hl he k hp.2
  rcases le_or_gt 0.64 (phi r (0.8/L) 0 p) with h|h
  · have ha := away_price hp' h ht
    refine ⟨?_,Or.inl ha⟩
    have hx0 : 0 ≤ x k.clock p := mul_nonneg (by positivity) (eta_nn _ hp')
    apply (mul_le_mul_of_nonneg_right ha hx0).trans
    nlinarith [mul_le_mul_of_nonneg_left (le_max_right p (3/8)) k.slope.le]
  have hc := central hr hl he k hp.2 h
  have hb := left_center hp' hp.2.le hl he ht
    ⟨phi_nonneg r k.join le_rfl ⟨hp.1.le,hp'.2⟩,phi_cap hl he hp.2.le⟩ hc.1 hc.2
  refine ⟨hb.1,Or.inr ⟨hb.2,?_⟩⟩
  have hs : (L*(1-2*p))^2 ≤ 0.64 := by rw [mul_pow]; exact hc.1.trans h.le
  have ha : L*(1-2*p) ≤ 0.8 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left p (3/8)) k.slope.le]

theorem uniform : Uniform k.clock k.strip.m L := by
  have hr' : (29929:ℝ) ≤ r := by exact_mod_cast hr
  have hb : ∀ p ∈ Ico (1/2:ℝ) 1, clockRate k.clock p * x k.clock p ≤ 22 := by
    intro p hp
    apply right_price ⟨by linarith [hp.1],hp.2⟩ _ (right_x hr k hp.1)
    intro h
    exact (lt_of_not_ge (fun ha => (ne_of_gt h) (beyond k ha))).le.trans (tailE_close hr).2
  constructor
  · intro p hp
    have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hp.1,by linarith [hp.2]⟩
    refine left_decay hl he ⟨hp.1,hp.2.le⟩ ?_ (k.budget p hp') ?_
      (fun h => mid_m_full k ⟨h,hp.2⟩) ?_
    · exact exp_le_exp.mpr (neg_le_neg (phi_cap hl he hp.2.le))
    · rcases lt_or_ge p (3/8) with h|h
      · exact low_m k ⟨hp.1,h⟩
      exact (show (1:ℝ) ≤ L by linarith).trans (mid_m k ⟨h,hp.2⟩)
    · nlinarith [left_x hr hl he k hp.2,
        mul_le_mul_of_nonneg_left (le_max_left p (3/8)) k.slope.le]
  · intro p hp
    have ha := right_decay hr hp (k.budget p ⟨by linarith [hp.1],hp.2⟩)
      (high_m hr k hp).1 (fun h => ((high_m hr k hp).2 h.le).le)
    exact ⟨ha.1,ha.2,right_x hr k hp.1,hb p hp⟩
  · intro p hp
    rcases lt_or_ge p (1/2) with h|h
    · exact (left_rate hr hl he k ⟨hp.1,h⟩).1
    exact (hb p ⟨h,hp.2⟩).trans (by linarith)
  · intro p hp
    rcases lt_or_ge p (1/2) with h|h
    · exact (left_rate hr hl he k ⟨hp.1,h⟩).2
    have hx : x k.clock p ≤ 0.001 :=
      (right_x hr k h).trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
    have hx0 : 0 ≤ x k.clock p := mul_nonneg (by positivity) (eta_nn _ hp)
    right
    refine ⟨?_,by linarith⟩
    rw [sq,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hb p ⟨h,hp.2⟩) hx0).trans (by linarith)

end TwoColours.Tail
