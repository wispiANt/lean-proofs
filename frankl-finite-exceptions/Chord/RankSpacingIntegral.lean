module

public import Chord.RankSpacingLower
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! Rational comparisons of the adjacent-rank integral at 11/10. -/

open Set MeasureTheory
open scoped Interval

namespace Chord

private theorem exp_weighted_cubic_integral (a b c d t : ℝ) :
    (∫ s in (0 : ℝ)..t, (a+b*s+c*s^2+d*s^3)*Real.exp (-s)) =
      (a+b+2*c+6*d)-
        Real.exp (-t)*((a+b+2*c+6*d)+(b+2*c+6*d)*t+(c+3*d)*t^2+d*t^3) := by
  let H (s : ℝ) := (a+b+2*c+6*d)+(b+2*c+6*d)*s+(c+3*d)*s^2+d*s^3
  let F (s : ℝ) := -Real.exp (-s)*H s
  have hF (s : ℝ) : HasDerivAt F ((a+b*s+c*s^2+d*s^3)*Real.exp (-s)) s := by
    have hE := (hasDerivAt_id s).neg.exp.neg
    have hP := ((((hasDerivAt_id s).const_mul (b+2*c+6*d)).const_add (a+b+2*c+6*d)).add
      (((hasDerivAt_id s).pow 2).const_mul (c+3*d))).add
      (((hasDerivAt_id s).pow 3).const_mul d)
    convert hE.mul hP using 1
    · rfl
    · simp only [id_eq,Pi.neg_apply,Pi.add_apply,Pi.pow_apply,mul_one]
      norm_num
      ring
  have hc : Continuous (fun s : ℝ => (a+b*s+c*s^2+d*s^3)*Real.exp (-s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) (hc.intervalIntegrable _ _)]
  simp [F,H]
  ring

private theorem exp_neg_eleven_tenths_lt : Real.exp (-(11/10 : ℝ)) < 3329/10000 := by
  have hh : (10000/3329 : ℝ) < Real.exp (11/10) := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 11/10 by norm_num) 9)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [Real.exp_neg,show (3329/10000 : ℝ) = (10000/3329 : ℝ)⁻¹ by norm_num]
  exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 10000/3329)).mpr hh

private theorem rate_two_base : (101/100 : ℝ) <
    ∫ s in (0 : ℝ)..(11/10), (1+s+s^2/4)*Real.exp (-s) := by
  have he : (∫ s in (0 : ℝ)..(11/10), (1+s+s^2/4)*Real.exp (-s)) =
      ∫ s in (0 : ℝ)..(11/10), (1+1*s+(1/4)*s^2+0*s^3)*Real.exp (-s) := by
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [he,exp_weighted_cubic_integral]
  norm_num
  linarith only [exp_neg_eleven_tenths_lt]

private theorem rate_two_linear : (1/5 : ℝ) <
    ∫ s in (0 : ℝ)..(11/10), (s/2+s^2/4)*Real.exp (-s) := by
  calc
    _ < (0+(1/2)+2*(1/4)+6*0)-
        Real.exp (-(11/10 : ℝ))*((0+(1/2)+2*(1/4)+6*0)+((1/2)+2*(1/4)+6*0)*(11/10)+
          ((1/4)+3*0)*(11/10)^2+0*(11/10)^3) := by
        norm_num
        linarith only [exp_neg_eleven_tenths_lt]
    _ = _ := by
      rw [← exp_weighted_cubic_integral]
      apply intervalIntegral.integral_congr
      intro s _
      ring

private theorem rate_three_base : (1+1/27 : ℝ) <
    ∫ s in (0 : ℝ)..(11/10), (1+s/3)^3*Real.exp (-s) := by
  calc
    _ < (1+1+2*(1/3)+6*(1/27))-
        Real.exp (-(11/10 : ℝ))*((1+1+2*(1/3)+6*(1/27))+(1+2*(1/3)+6*(1/27))*(11/10)+
          ((1/3)+3*(1/27))*(11/10)^2+(1/27)*(11/10)^3) := by
        norm_num
        linarith only [exp_neg_eleven_tenths_lt]
    _ = _ := by
      rw [← exp_weighted_cubic_integral]
      apply intervalIntegral.integral_congr
      intro s _
      ring

private theorem one_add_div_pow_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {s : ℝ} (hs : 0 ≤ s) :
    (1+s/(m : ℝ))^m ≤ (1+s/(n : ℝ))^n := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn₀ : 0 < (n : ℝ) := hm₀.trans_le (Nat.cast_le.mpr hmn)
  have h := one_add_mul_self_le_rpow_one_add (s := s/(n : ℝ))
    (by linarith only [div_nonneg hs hn₀.le])
    (p := (n : ℝ)/(m : ℝ)) ((one_le_div hm₀).mpr (Nat.cast_le.mpr hmn))
  rw [show (n : ℝ)/(m : ℝ)*(s/(n : ℝ)) = s/(m : ℝ) by field_simp] at h
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+s/(m : ℝ)) h m
  simp_rw [← Real.rpow_natCast] at he
  rw [← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ hm₀.ne',Real.rpow_natCast] at he
  simpa only [Real.rpow_natCast] using he

theorem integral_rank_spacing_lt_at_eleven_tenths {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2*n+1 ≤ m) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (1/3)) :
    1+q/(m : ℝ) < ∫ s in (0 : ℝ)..(11/10), rankIntegrand n m q s := by
  have hm₅ : 5 ≤ m := by omega
  have hn₀ : 0 < n := by omega
  have hqn : q < (n : ℝ) := hq.2.trans_lt (by have h : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith only [h])
  let W := rankIntegrand n m q
  have hW : Continuous W := by unfold W rankIntegrand; fun_prop
  have hw (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (11/10)) :
      ((1+s/(n : ℝ))^n*(1+q*s/((n : ℝ)+s)))*Real.exp (-s) ≤ W s :=
    mul_le_mul (rank_spacing_first_factor hn₀ hq.1 hqn hs.1)
      (rank_spacing_second_factor hm₅ hq.1 hs) (Real.exp_pos _).le
      (pow_nonneg (add_nonneg zero_le_one (div_nonneg hs.1 (sub_nonneg.mpr hqn.le))) _)
  have hInt : ∀ {F : ℝ → ℝ}, Continuous F →
      (∀ s ∈ Icc (0 : ℝ) (11/10), F s ≤ W s) →
      (∫ s in (0 : ℝ)..(11/10), F s) ≤ ∫ s in (0 : ℝ)..(11/10), W s :=
    fun hF hle => intervalIntegral.integral_mono_on (by norm_num)
      (hF.intervalIntegrable _ _) (hW.intervalIntegrable _ _) hle
  by_cases hk : n ≤ 3
  · have hbase {s : ℝ} (hs : 0 ≤ s) : 1+s+s^2/4 ≤ (1+s/(n : ℝ))^n := by
      have hh := one_add_div_pow_mono (m := 2) (by decide) hn hs
      simpa only [Nat.cast_ofNat,show ∀ u : ℝ, (1+u/2)^2=1+u+u^2/4 by intro; ring] using hh
    have hterm (s : ℝ) (hs : 0 ≤ s) : ((1+s/(n : ℝ))^n)*(q*s/((n : ℝ)+s)) =
        q*(s/(n : ℝ))*((1+s/(n : ℝ))^(n-1)) := by
      have hnP : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
      have ht : 0 < (n : ℝ)+s := add_pos_of_pos_of_nonneg hnP hs
      calc
        _ = ((1+s/(n : ℝ))^(n-1)*(1+s/(n : ℝ)))*(q*s/((n : ℝ)+s)) := by
          rw [← pow_succ,Nat.sub_add_cancel hn₀]
        _ = _ := by field_simp [hnP.ne',ht.ne']
    have hQ (a : ℝ) (hQa : q/(m : ℝ) ≤ a*q/5+1/100)
        (hCmp : ∀ s ∈ Icc (0 : ℝ) (11/10),
          q*a*(s/2+s^2/4) ≤ (1+s/(n : ℝ))^n*(q*s/((n : ℝ)+s)))
        (ha : 0 ≤ a) :
        1+q/(m : ℝ) < ∫ s in (0 : ℝ)..(11/10), W s := by
      have ht (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (11/10)) :
          ((1+s+s^2/4)+q*a*(s/2+s^2/4))*Real.exp (-s) ≤ W s :=
        (mul_le_mul_of_nonneg_right (by
          rw [show (1+s/(n : ℝ))^n*(1+q*s/((n : ℝ)+s)) =
            (1+s/(n : ℝ))^n+(1+s/(n : ℝ))^n*(q*s/((n : ℝ)+s)) by ring]
          exact add_le_add (hbase hs.1) (hCmp s hs))
          (Real.exp_pos _).le).trans (hw s hs)
      have hI := hInt (by fun_prop) ht
      have he (s : ℝ) :
          ((1+s+s^2/4)+q*a*(s/2+s^2/4))*Real.exp (-s) =
            (1+s+s^2/4)*Real.exp (-s)+q*a*((s/2+s^2/4)*Real.exp (-s)) := by ring
      simp_rw [he] at hI
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul] at hI
      have hR := mul_le_mul_of_nonneg_left rate_two_linear.le (mul_nonneg hq.1 ha)
      linarith only [hI,rate_two_base,hR,hQa]
    by_cases h₂ : n = 2
    · subst n
      apply hQ 1 _ _ (by norm_num)
      · have hh := div_le_div_of_nonneg_left hq.1 (show (0 : ℝ) < 5 by norm_num) (Nat.cast_le.mpr hm₅)
        linarith only [hh]
      · intro s hs
        rw [hterm s hs.1]
        norm_num
        ring_nf
        rfl
    · have h₃ : n = 3 := by omega
      subst n
      apply hQ (2/3) ?_ ?_ (by norm_num)
      · have hm₇ : (7 : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
        have hh := div_le_div_of_nonneg_left hq.1 (show (0 : ℝ)<7 by norm_num) hm₇
        linarith only [hh,hq.2]
      · intro s hs
        rw [hterm s hs.1]
        norm_num
        nlinarith only [mul_nonneg hq.1 hs.1,mul_nonneg hq.1 (sq_nonneg s),
          mul_nonneg hq.1 (pow_nonneg hs.1 3)]
  · have hn₃ : 3 ≤ n := by omega
    have hm₉ : (9 : ℝ) ≤ m := by exact_mod_cast (show (9 : ℕ) ≤ m by omega)
    have hqm := div_le_div_of_nonneg_left hq.1 (show (0 : ℝ) < 9 by norm_num) hm₉
    have hq9 := div_le_div_of_nonneg_right hq.2 (show (0 : ℝ) ≤ 9 by norm_num)
    have hI := hInt (F := fun s => (1+s/3)^3*Real.exp (-s)) (by fun_prop) (by
      intro s hs
      have hh := one_add_div_pow_mono (m := 3) (by decide) hn₃ hs.1
      norm_num at hh
      have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
      have hpos : 0 ≤ q*s/((n : ℝ)+s) :=
        div_nonneg (mul_nonneg hq.1 hs.1) (add_nonneg hnR.le hs.1)
      exact (mul_le_mul_of_nonneg_right (hh.trans (le_mul_of_one_le_right
        (pow_nonneg (add_nonneg zero_le_one (div_nonneg hs.1 hnR.le)) _) (by linarith only [hpos]))) (Real.exp_pos _).le).trans (hw s hs))
    linarith only [hqm,hq9,rate_three_base,hI]

end Chord
