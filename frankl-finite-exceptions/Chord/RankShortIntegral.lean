module

public import Chord.RankShortAnalytic

@[expose] public section

/-! The upper integral bound excludes an adjacent spacing at most 91/100
when the lower rank has a nonpositive offset. -/

open Set MeasureTheory

namespace Chord

private theorem rank_short_integral_lt {n m : ℕ} (hn : 0 < n) (hm : 5 ≤ m)
    {c q : ℝ} (hc : c ∈ Icc 0 (91/100)) (hq : q ∈ Icc (-(1-c)) 0) :
    (∫ t in (0 : ℝ)..c, rankIntegrand n m q t) < 1+q/(m : ℝ) := by
  have hq' : q ∈ Icc (-1) 0 := ⟨by linarith only [hq.1,hc.1], hq.2⟩
  have hR : IntervalIntegrable (rankIntegrand n m q) volume 0 c := by
    apply Continuous.intervalIntegrable
    unfold rankIntegrand
    fun_prop
  have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith only [hmR]
  have hU (t : ℝ) (ht : t ∈ Icc 0 c) :
      rankIntegrand n m q t ≤
        Real.exp (t/(m : ℝ)-((m : ℝ)-1)*t^2/(2*(m : ℝ)^2)) :=
    rankIntegrand_le_short_exponential hn hm hq' ⟨ht.1,ht.2.trans (hc.2.trans (by norm_num))⟩
  by_cases hm₅ : m = 5
  · subst m
    let F (t : ℝ) := 1+t/5+((11/20)/25-2/25)*t^2+(2/625)*t^4
    let primitive (t : ℝ) :=
      t+t^2/10+((11/20)/25-2/25)*t^3/3+(2/625)*t^5/5
    have hF : Continuous F := by unfold F; fun_prop
    have hD (t : ℝ) : HasDerivAt primitive (F t) t := by
      unfold primitive F
      have h := (((hasDerivAt_id t).add ((hasDerivAt_id t).pow 2 |>.div_const 10)).add
        ((((hasDerivAt_id t).pow 3).const_mul ((11/20)/25-2/25)).div_const 3)).add
          ((((hasDerivAt_id t).pow 5).const_mul (2/625)).div_const 5)
      convert h using 1
      · rfl
      · norm_num [id_eq]
        ring
    have hFrac (t : ℝ) (ht : t ∈ Icc 0 c) : rankIntegrand n 5 q t ≤ F t := by
      have ht₁ : t ≤ 1 := ht.2.trans (hc.2.trans (by norm_num))
      have hX : t/5 ∈ Icc (0 : ℝ) (1/5) := by constructor <;> linarith only [ht.1,ht₁]
      have hY : 0 ≤ (2/25 : ℝ)*t^2 := by positivity
      have he := hU t ht
      have heq : t/5-(5-1)*t^2/(2*5^2)=t/5+ -((2/25)*t^2) := by ring
      change rankIntegrand n 5 q t ≤ Real.exp (t/5-(5-1)*t^2/(2*5^2)) at he
      rw [heq,Real.exp_add] at he
      have hQ := exp_neg_le_quadratic hY
      have hpos := Real.exp_pos (t/5)
      have hD₁ : -((2/25)*t^2)+(2/625)*t^4 ≤ 0 := by
        have hh := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ht.1 ht₁ 2) (sq_nonneg t)
        nlinarith only [hh,sq_nonneg t]
      have hX₁ : 1 ≤ Real.exp (t/5) := Real.one_le_exp_iff.mpr hX.1
      have hT := exp_le_quadratic_at_one_fifth hX
      calc
        _ ≤ Real.exp (t/5)*Real.exp (-((2/25)*t^2)) := he
        _ ≤ Real.exp (t/5)*(1-((2/25)*t^2)+((2/25)*t^2)^2/2) :=
          mul_le_mul_of_nonneg_left hQ hpos.le
        _ = Real.exp (t/5)+Real.exp (t/5)*(-((2/25)*t^2)+(2/625)*t^4) := by ring
        _ ≤ _ := by
          unfold F
          have hC := mul_le_mul_of_nonpos_right hX₁ hD₁
          nlinarith only [hC,hT]
    have hI := intervalIntegral.integral_mono_on hc.1 hR (hF.intervalIntegrable _ _) hFrac
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hF.intervalIntegrable _ _)] at hI
    have hzero : primitive 0 = 0 := by norm_num [primitive]
    rw [hzero, sub_zero] at hI
    let G (t : ℝ) := primitive t - (1-(1-t)/5)
    have hG : MonotoneOn G (Icc 0 (91/100)) := by
      have hG' (t : ℝ) : HasDerivAt G (F t-1/5) t := by
        have hh := (hD t).sub ((((hasDerivAt_id t).const_sub 1).div_const 5).const_sub 1)
        convert hh using 1
        · rfl
        · norm_num
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun t _ => (hG' t).continuousAt.continuousWithinAt
      · exact fun t _ => (hG' t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hG' t).deriv]
        have hs := interior_subset ht
        have ht' : t ≤ 1 := hs.2.trans (by norm_num)
        have hpow := pow_le_pow_left₀ hs.1 ht' 2
        unfold F
        nlinarith only [hs.1,hpow,show 0 ≤ t^4 by positivity]
    have hEnd : G (91/100) < 0 := by norm_num [G,primitive]
    have hG₀ := (hG hc ⟨by norm_num,le_rfl⟩ hc.2).trans_lt hEnd
    unfold G at hG₀
    have hq₀ := div_le_div_of_nonneg_right hq.1 (by norm_num : (0 : ℝ) ≤ 5)
    push_cast
    linarith only [hI,hG₀,hq₀]
  · have hm₆ : (6 : ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
    let F (t : ℝ) := 1+t/6+(11/20)*(t/6)^2
    let primitive (t : ℝ) := t+t^2/12+(11/20)*t^3/108
    have hF : Continuous F := by unfold F; fun_prop
    have hD (t : ℝ) : HasDerivAt primitive (F t) t := by
      unfold primitive F
      have h := ((hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div_const 12)).add
        ((((hasDerivAt_id t).pow 3).const_mul (11/20)).div_const 108)
      convert h using 1
      · rfl
      · norm_num [id_eq]
        ring
    have hFrac (t : ℝ) (ht : t ∈ Icc 0 c) : rankIntegrand n m q t ≤ F t := by
      have h₁ := div_le_div_of_nonneg_left ht.1 (by norm_num : (0 : ℝ) < 6) hm₆
      have h₂ : 0 ≤ ((m : ℝ)-1)*t^2/(2*(m : ℝ)^2) :=
        div_nonneg (mul_nonneg (by linarith only [hm₆]) (sq_nonneg _)) (by positivity)
      apply (hU t ht).trans
      exact (Real.exp_le_exp.mpr ((sub_le_self _ h₂).trans h₁)).trans
        (exp_le_quadratic_at_one_fifth ⟨div_nonneg ht.1 (by norm_num),by linarith only [ht.2,hc.2]⟩)
    have hI := intervalIntegral.integral_mono_on hc.1 hR (hF.intervalIntegrable _ _) hFrac
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hF.intervalIntegrable _ _)] at hI
    have hzero : primitive 0 = 0 := by norm_num [primitive]
    rw [hzero, sub_zero] at hI
    have hq₀ := div_le_div_of_nonneg_right hq.1 hm₀.le
    have hq₁ : -(1-c)/6 ≤ -(1-c)/(m : ℝ) := by
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (by linarith only [hc.2]) (by norm_num) hm₆)
    have hpow₂ := pow_le_pow_left₀ hc.1 hc.2 2
    have hpow₃ := pow_le_pow_left₀ hc.1 hc.2 3
    unfold primitive at hI
    nlinarith only [hq₀,hq₁,hI,hpow₂,hpow₃,hc.2]

theorem short_rank_integral_not_eq {n m : ℕ} (hn : 0 < n) (hm : 5 ≤ m)
    {c q : ℝ} (hc : c ∈ Ioo 0 1) (hq : q ∈ Icc (-(1-c)) 0)
    (he : (∫ t in (0 : ℝ)..c, rankIntegrand n m q t) = 1+q/(m : ℝ)) :
    (91/100 : ℝ) < c := by
  by_contra! h
  exact (ne_of_lt (rank_short_integral_lt hn hm ⟨hc.1.le,h⟩ hq)) he

end Chord
