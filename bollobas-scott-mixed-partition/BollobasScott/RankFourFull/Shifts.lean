module

public import BollobasScott.RankFourFull.Packing

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset Reserve Hub
attribute [local instance] Block.fin
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

@[simp] lemma slow_zero : slow 0 = 0 := by norm_num [slow,tilt]
@[simp] lemma fast_zero : fast 0 = 0 := by norm_num [fast,fastPoly,fastRatio,tilt]
@[simp] lemma slow_one : slow 1 = 1 := by norm_num [slow]

theorem shift_bounds {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ slow t ∧ slow t ≤ fast t ∧ fast t ≤ 1 := by
  obtain ⟨a,b⟩ := ht
  have n : 0 ≤ tilt t := by unfold tilt; positivity
  have q : 0 ≤ 1-t^2 := by nlinarith
  have low : 0 ≤ slow t := by
    have k : t^3 ≤ t := by linarith only [mul_nonneg a q]
    unfold slow
    have l : tilt t ≤ t := by unfold tilt; linarith
    linarith only [mul_nonneg n (sq_nonneg t),l]
  have high : 0 ≤ 1-slow t := by unfold slow; linarith [mul_nonneg n q]
  have pos : 0 < 1+tilt t := by linarith
  rw [fast,ite_eq_left a]
  refine ⟨low,le_trans ?_ (le_max_right _ _),max_le ?_ ?_⟩
  · rw [fastRatio,le_sub_comm,div_le_iff₀ pos]
    linarith only [mul_nonneg high n]
  · unfold fastPoly
    exact le_trans (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr b))) b
  · exact sub_le_self _ (div_nonneg high pos.le)

lemma shift_abs {t : ℝ} (ht : |t| ≤ 1) : |slow t| ≤ 1 ∧ |fast t| ≤ 1 := by
  obtain ⟨a,b,c⟩ := shift_bounds (show |t| ∈ Set.Icc (0:ℝ) 1 from ⟨abs_nonneg _,ht⟩)
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at a b c
    exact ⟨by rw [abs_of_nonneg a]; exact b.trans c,by rwa [abs_of_nonneg (a.trans b)]⟩
  rw [abs_of_nonpos p,slow_neg] at a
  rw [abs_of_nonpos p,slow_neg,fast_neg] at b
  rw [abs_of_nonpos p,fast_neg] at c
  rw [abs_of_nonpos (by linarith : slow t ≤ 0),abs_of_nonpos (by linarith : fast t ≤ 0)]
  exact ⟨b.trans c,c⟩

lemma tilt_ct : Continuous tilt := by unfold tilt; fun_prop
lemma slow_ct : Continuous slow := by unfold slow tilt; fun_prop

theorem fast_ct : ContinuousOn fast (Set.Icc (-1:ℝ) 1) := by
  let g := fun t => max (fastPoly t) (fastRatio t)
  have cont : ContinuousOn g (Set.Icc (0:ℝ) 1) := by
    have poly : Continuous fastPoly := by unfold fastPoly; fun_prop
    unfold g fastRatio
    refine continuous_max.comp_continuousOn (poly.continuousOn.prodMk ?_)
    apply continuousOn_const.sub
    apply (continuous_const.sub slow_ct).continuousOn.div (continuous_const.add tilt_ct).continuousOn
    intro t ht
    have nn : 0 ≤ tilt t := by have := ht.1; unfold tilt; positivity
    exact (show 0 < 1 + tilt t by linarith).ne'
  have ext : fast = fun t => g (max t 0) - g (max (-t) 0) := by
    have zero : g 0 = 0 := by norm_num [g,fastPoly,fastRatio,tilt]
    funext t
    unfold fast
    split
    next p => rw [max_eq_left p,max_eq_right (neg_nonpos.mpr p),zero,sub_zero]
    next p =>
      rw [max_eq_right (not_le.mp p).le,max_eq_left (neg_nonneg.mpr (not_le.mp p).le),
        zero,zero_sub]
  rw [ext]
  exact (cont.comp (continuous_id.max continuous_const).continuousOn
    (fun _ ht => ⟨le_max_right _ _,max_le ht.2 zero_le_one⟩)).sub
    (cont.comp (continuous_neg.max continuous_const).continuousOn
      (fun _ ht => ⟨le_max_right _ _,max_le (by linarith only [ht.1]) zero_le_one⟩))

end
end BollobasScott.RankFour.Full
