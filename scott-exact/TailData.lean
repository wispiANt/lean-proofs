module

public import TailBounds

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours.Tail
open Entropy
variable {r : ℕ} {L p : ℝ} (hr : 29929 ≤ r) (hl : 173 ≤ L) (he : L^2 = r)
variable (k : Knots r (3/8) (tailE r) L (0.8/L) 0)
include k

lemma low_m (hp : p ∈ Ioo (0:ℝ) (3/8)) : 1 ≤ k.strip.m p := by
  have hh : 0 < k.strip.h p := hp.1.trans_le (k.strip.above _ ⟨hp.1,by linarith [hp.2]⟩)
  rw [Strip.m,ite_eq_left (show p < k.strip.F from hp.2)]
  have hz : k.strip.P p = 0 := by
    change phiP r (0.8/L) 0 p = 0
    rw [phiP,ite_eq_left (hp.2.trans k.f.2),mul_zero,zero_mul]
  rw [hz,add_zero]
  have hd := k.strip.delta.1
  exact le_add_of_nonneg_right (by positivity)

lemma mid_m_full (hp : p ∈ Ico (3/8:ℝ) (1/2)) : L+1 ≤ k.strip.m p := by
  rw [Strip.m,ite_eq_right (not_lt.mpr (show k.strip.F ≤ p from hp.1)),
    ite_eq_left (show p < k.strip.E from hp.2.trans k.e.1)]
  change L+1 ≤ 1+branch r (tailE r) L p
  rw [branch,ite_eq_left hp.2]; linarith

lemma mid_m (hp : p ∈ Ico (3/8:ℝ) (1/2)) : L ≤ k.strip.m p := by
  rw [Strip.m,ite_eq_right (not_lt.mpr (show k.strip.F ≤ p from hp.1)),
    ite_eq_left (show p < k.strip.E from hp.2.trans k.e.1)]
  change L ≤ 1+branch r (tailE r) L p
  rw [branch,ite_eq_left hp.2]; linarith

include hr in
lemma high_m (hp : p ∈ Ico (1/2:ℝ) 1) :
    (p ≤ tailE r → 10 ≤ k.strip.m p) ∧
    (tailE r ≤ p → 1-p+r*(2*p-1) = (1-p)*k.strip.m p) := by
  rw [Strip.m,ite_eq_right (not_lt.mpr (show k.strip.F ≤ p from k.half.le.trans hp.1)),
    show k.strip.E = tailE r from rfl]
  split
  next h =>
    refine ⟨fun _ => ?_,fun h' => False.elim ((not_lt.mpr h') h)⟩
    change 10 ≤ 1+branch r (tailE r) L p
    rw [branch,ite_eq_right (not_lt.mpr hp.1),tailE_slope hr]; norm_num
  next h =>
    change (p ≤ tailE r → 10 ≤ 1+phiP r (0.8/L) 0 p) ∧
      (tailE r ≤ p → 1-p+r*(2*p-1) = (1-p)*(1+phiP r (0.8/L) 0 p))
    rw [phiP,ite_eq_right (by linarith [hp.1,k.join.1])]
    constructor
    · intro ha
      rw [le_antisymm ha (le_of_not_gt h),← upperSlope,tailE_slope hr]; norm_num
    · intro _
      have hq := sub_pos.mpr hp.2
      field_simp

include hr hl he in
theorem many_data : ManyData k.clock (clockRate k.clock) k.strip.dh k.strip.m L := by
  have hr' : (29929:ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨hl,he,k.budget,fun _ hp => left_budget hl he k hp.2,
    fun _ hp => low_m k hp,fun _ hp => mid_m k hp,?_,fun _ hp => cap hr hl he k hp,
    ?_,?_,?_,clockRate_nn k.clock⟩
  · intro p hp
    rcases le_total p (tailE r) with h | h
    · nlinarith [(high_m hr k hp).1 h,(tailE_close hr).2]
    rw [← (high_m hr k hp).2 h]
    have hs := tailE_slope hr
    rw [upperSlope,div_eq_iff (sub_pos.mpr k.hi).ne'] at hs
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r),(tailE_close hr).2]
  · intro p hp
    have hn : 0 < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
    apply le_of_mul_le_mul_left _ hn
    refine (right_x hr k hp.1).trans ?_
    rw [Nat.cast_sub (by omega),Nat.cast_one,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro p hp
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hp.2)
    linarith [k.strip.upper p hp,k.strip.above p hp]
  · intro p hp
    refine price_bound hl he hp (cap hr hl he k hp) (φ := phi r (0.8/L) 0 p) rfl
      (central hr hl he k) ?_ (right_x hr k)
    intro _ h
    exact (lt_of_not_ge (fun ha => (ne_of_gt h) (beyond k ha))).le.trans (tailE_close hr).2

end TwoColours.Tail
