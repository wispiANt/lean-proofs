module

public import CanonicalCell

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r : ℕ} {a b d w v : ℝ} (P : Data r a b d w)

include P in
lemma rate_one (hr : 34 ≤ r) (hd : a-b/r ≤ d) : 1/a ≤ rate0 r a b d := by
  have hb := P.hb
  have ha := P.ha
  have hp := P.rank_pos
  have hq := sub_pos.mpr P.di.2
  have hx : (1-d)/b ≤ 1+1/r := by
    rw [div_le_iff₀ hb]; linarith [P.sum,show (1/(r:ℝ))*b = b/r by ring]
  have hw : ((1-d)/b)^r ≤ 3 := by
    have hu := Real.add_one_le_exp (1/(r:ℝ))
    apply (pow_le_pow_left₀ (div_pos hq hb).le (hx.trans (by linarith only [hu] : 1+1/(r:ℝ) ≤ Real.exp (1/(r:ℝ)))) r).trans
    rw [← Real.exp_natCast_mul,mul_one_div,div_self hp.ne']
    linarith [Real.exp_one_lt_d9]
  have ht : 0 ≤ a/b-1 := by linarith [P.lo]
  have ht' : a/b-1 ≤ 1 := by linarith [P.hi]
  have he := P.speed_eq P.di le_rfl
  rw [speed,ite_eq_right (lt_irrefl d),D,(P.coord_eq d).1] at he
  rw [he,le_div_iff₀ hq,le_div_iff₀ (by positivity)]
  have hz : 1/a*(1-d) ≤ 2 := by
    rw [one_div,inv_mul_le_iff₀ ha]
    linarith [P.dp,P.toSplit.floor]
  have hw' := mul_le_mul ht' hw (by positivity) zero_le_one
  have hr' : (34:ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [mul_le_mul hz (add_le_add (le_refl (1:ℝ)) hw') (by positivity) (by norm_num)]

lemma pref_four (hr : 34 ≤ r) (hd : a-b/r ≤ d) (hv : v ∈ Ioo (0:ℝ) 1) (hv' : v ≤ 3/4) :
    P.pref v ≤ 4 := by
  have ha := P.ha
  have hh : 0 < P.clock.h v := P.rp v
  have hn : 1 ≤ P.clock.h v * logSlope (r:=r) (a:=a) (b:=b) (d:=d) (w:=w) v := by
    rw [logSlope,growth]
    have hs := (P.sn v).1
    have ht := P.rp v
    have hw := P.wpos hv
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by unfold drag; positivity : 0 ≤ drag r a w v * weight r a b d v)) hh.le)
    rcases le_total v a with h|h
    · have hl : rate0 r a b d ≤ speed r a b d v := by
        unfold speed lambda
        split
        next g => linarith [div_le_div_of_nonneg_left P.rank_pos.le hv.1 g.le]
        next g => exact P.rate_mono P.di hv (le_of_not_gt g)
      rw [drag,(P.left h).2,mul_zero,zero_div,sub_zero]
      apply le_trans _ (mul_le_mul_of_nonneg_left ((P.rate_one hr hd).trans hl) hh.le)
      change 1 ≤ ramp a w v * _
      rw [(P.left h).1,mul_one_div,one_le_div ha]
      linarith [P.wp]
    · have ht' := P.rate_mono P.ap hv h
      rw [P.at_a] at ht'
      have h1 : (r:ℝ) ≤ ramp a w v * speed r a b d v := by
        rw [speed,ite_eq_right (not_lt.mpr (P.da.le.trans h))]
        exact (div_le_iff₀' ht).mp ((div_le_div_of_nonneg_left P.rank_pos.le ha
          (h.trans (P.above v))).trans ht')
      change 1 ≤ ramp a w v * _
      rw [mul_sub,drag,mul_div_cancel₀ _ ht.ne']
      have hu := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (r-1)) (P.sn v).2
      rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at hu ⊢
      linarith
  have hq : 1/4 ≤ 1-v := by linarith
  rw [pref,mul_right_comm]
  exact (div_le_iff₀ (mul_pos (zero_lt_one.trans_le hn) (sub_pos.mpr hv.2))).mpr
    (by linarith [mul_le_mul hn hq (by norm_num) (zero_le_one.trans hn)])

end AllColours.Bounded.Data
