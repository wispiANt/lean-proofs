module

public import Chord.ChordPositiveLowerETail
public import Chord.ChordPositiveCTailPolynomial

@[expose] public section

/-! The positive C bound for arguments at least 12, uniformly
in all means at most one half and all allowed deficits. -/

open Set

namespace Chord.AnalyticKernel

set_option maxHeartbeats 600000 in
private theorem positiveTailRatio_scaled_bounds {m a : ℝ}
    (hm : m ∈ Ioc (0 : ℝ) (1/2)) (ha : 12 ≤ a) :
    let p := 1-m
    let r := kernelRatio m a
    99/100 ≤ p*r ∧ p*r ≤ 1 := by
  intro p r
  have ha' : 0 < a := by linarith only [ha]
  have hm' : m < 1 := by linarith only [hm.2]
  have hp : 0 < p := sub_pos.mpr hm'
  let q := Real.exp (-p*a)
  let Y := 1-Real.exp (-a)
  let K := 1-q-p*q*psi a m
  have hK : K = p*q*g m a := by
    rw [mul_assoc, show q*g m a = (1-q)/p-q*psi a m from compact_scaled_g_pos hm'.ne a]
    dsimp only [K]
    field_simp [hp.ne'] <;> ring
  have hI : 0 < integrand m a :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha'))
  have hq₀ : 0 < q := Real.exp_pos _
  have hY' : 0 < Y := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha'))
  have hqI : q*integrand m a = Y := by
    unfold q integrand Y
    rw [← mul_assoc,← Real.exp_add,show -p*a + -m*a = -a by dsimp [p]; ring,
      mul_sub,mul_one,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hpr : p*r = K/Y := by
    calc
      _ = (p*q*g m a)/(q*integrand m a) := by
        unfold r kernelRatio
        field_simp [hq₀.ne',hI.ne'] <;> ring
      _ = _ := by rw [hK,hqI]
  have hr₀ : 0 ≤ r := div_nonneg (g_nonneg m a) hI.le
  have hp_half : (1/2 : ℝ) ≤ p := by dsimp [p]; linarith only [hm.2]
  have hψ : psi a m ≤ a := by
    unfold psi
    have hc : Continuous (fun t : ℝ => Real.exp (-m*t)) := by fun_prop
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ha'.le
      (hc.intervalIntegrable 0 a) ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 a)
      (fun t ht => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hm.1.le) ht.1))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using h
  have hK₁ : (99/100 : ℝ) ≤ K := by
    by_cases hm₀ : m ≤ 1/3
    · have hp' : (2/3 : ℝ) ≤ p := by unfold p; linarith only [hm₀]
      have hpa : (8 : ℝ) ≤ p*a := by nlinarith only [mul_le_mul hp' ha (by norm_num) hp.le]
      have hq : q ≤ (3/8 : ℝ)^8 := by
        simpa only [q,neg_mul] using exp_neg_le_three_eighths_pow (n := 8) hpa
      have hqa : p*a*q ≤ 8*(3/8 : ℝ)^8 := by
        simpa only [q,neg_mul,pow_one,Nat.cast_ofNat] using
          pow_mul_exp_neg_le_rational_tail (k := 1) (n := 8) (by decide) hpa
      have hqψ := mul_le_mul_of_nonneg_left hψ (mul_nonneg hp.le hq₀.le)
      unfold K
      nlinarith only [hq,hqa,hqψ]
    · have hpa : (6 : ℝ) ≤ p*a := by
        nlinarith only [mul_le_mul hp_half ha (by norm_num) hp.le]
      have hq : q ≤ (3/8 : ℝ)^6 := by
        simpa only [q,neg_mul] using exp_neg_le_three_eighths_pow (n := 6) hpa
      have hψ' : psi a m ≤ 1/m := by
        apply (le_div_iff₀ hm.1).mpr
        rw [mul_comm,mean_mul_psi]
        linarith only [Real.exp_pos (-m*a)]
      have hpψ : p*psi a m ≤ 2 := by
        calc
          _ ≤ p*(1/m) := mul_le_mul_of_nonneg_left hψ' hp.le
          _ ≤ 2 := by
            rw [mul_one_div]
            exact (div_le_iff₀ hm.1).mpr (by unfold p; linarith only [le_of_not_ge hm₀])
      have h := mul_le_mul_of_nonneg_left hpψ hq₀.le
      unfold K
      nlinarith only [hq,h]
  have hYe : Y ≤ 1 := by unfold Y; linarith only [Real.exp_pos (-a)]
  constructor
  · rw [hpr]
    exact (le_div_iff₀ hY').mpr (by linarith only [hK₁,hYe])
  · have h := (kernelRatio_halfLine_bounds true ⟨hm.1,hm'⟩ ha').2
    change |r| ≤ 1/p at h
    rw [abs_of_nonneg hr₀] at h
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp h

private theorem positiveTail_weight_lower {d : ℕ} {m a δ V : ℝ}
    (hm : m ≤ 1/2) (ha : 12 ≤ a) (hV₀ : 0 ≤ lowerEOriginVariance m δ)
    (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ 1/4) :
    (50/13)*lowerEOriginVariance m δ ≤ curveW d m V a := by
  have hG := positive_tail_g_ge_hundred hm ha
  obtain ⟨hD,hw⟩ := compact_finite_scaledW_lower (d := d) (m := m) (s := a)
    (R := 1) (q := 1) (K := g m a) (ν := 1/4)
    zero_lt_one zero_lt_one (by norm_num) hV₀ hV hcap (by simp)
  norm_num only [one_mul] at hD hw
  apply le_trans ?_ hw
  apply (le_div_iff₀ hD).mpr
  have h := mul_le_mul_of_nonneg_left hG hV₀
  nlinarith only [h]

private theorem positiveTail_reciprocal_exp_bound {a : ℝ} (ha : 12 ≤ a) :
    1/(Real.exp a-1) ∈ Icc 0 (1/100) := by
  have ha' : 0 < a := by linarith only [ha]
  have hExp : (101 : ℝ) ≤ Real.exp a := by
    have h := Real.sum_le_exp_of_nonneg ha'.le 4
    norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
    have hasq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 12 by norm_num) ha 2
    nlinarith only [h,hasq,ha]
  have hden : 0 < Real.exp a-1 := by linarith only [hExp]
  exact ⟨div_nonneg zero_le_one hden.le, (div_le_iff₀ hden).mpr (by linarith only [hExp])⟩

theorem positiveC_tail_pointwise {d : ℕ} {a m δ V : ℝ} (ha : 12 ≤ a)
    (hm : m ∈ Ioc (0 : ℝ) (1/2)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ 1/4) :
    let r := kernelRatio m a
    let j := curveJ m δ a
    let A₁ := originCA₁ true m
    let A := originCA₀ true m+a*A₁
    0 ≤ (2-A)*(1-j+r/a)+A*curveW d m V a-A₁*|r|+a*lowerEBound m δ-(8/5-(6/25)*m) := by
  intro r j A₁ A
  let p := 1-m
  let x := 1/a
  let t := 1/(Real.exp a-1)
  let B := 1-j+r*x
  let w := curveW d m V a
  let A₀ := originCA₀ true m
  let Vb := lowerEOriginVariance m δ
  have ha' : 0 < a := by linarith only [ha]
  have hp : 0 < p := by dsimp [p]; linarith only [hm.2]
  have hx : x ∈ Icc 0 (1/12) :=
    ⟨by positivity, (div_le_div_iff_of_pos_left (by norm_num) ha' (by norm_num)).mpr ha⟩
  have hax : a*x=1 := by dsimp [x]; field_simp
  have hδ₀ : 0 ≤ δ := by linarith only [hδ.1,hm.2]
  have hVb : 0 ≤ Vb := by
    unfold Vb lowerEOriginVariance
    exact add_nonneg (mul_nonneg (by linarith only [hδ₀]) hp.le) (by positivity)
  have hw : (50/13)*Vb ≤ w := positiveTail_weight_lower hm.2 ha hVb hV hcap
  obtain ⟨hr,hr'⟩ := positiveTailRatio_scaled_bounds hm ha
  change 99/100 ≤ p*r at hr
  change p*r ≤ 1 at hr'
  have hr₀ : 0 ≤ r := nonneg_of_mul_nonneg_left (by linarith only [hr]) hp
  have ht₀ : 0 ≤ t := (positiveTail_reciprocal_exp_bound ha).1
  have ht : t ≤ 1/100 := (positiveTail_reciprocal_exp_bound ha).2
  have hj : j = r*(δ+t) := rfl
  have hBl : p-δ-1/100+(99/100)*x ≤ p*B := by
    have ht' : δ+t ≤ δ+1/100 := by linarith only [ht]
    have hj₁ := mul_le_mul hr' ht' (add_nonneg hδ₀ ht₀) (by norm_num)
    have hrx := mul_le_mul_of_nonneg_right hr hx.1
    dsimp [B]
    rw [hj]
    nlinarith only [hj₁,hrx]
  have hBu : p*B ≤ p-(99/100)*δ+x := by
    have hj₀ := mul_le_mul hr (le_add_of_nonneg_right ht₀) hδ₀ (mul_nonneg hp.le hr₀)
    have h := mul_le_mul_of_nonneg_right hr' hx.1
    dsimp [B]
    rw [hj]
    nlinarith only [hj₀,h]
  have hAw : 0 ≤ A₀*x+A₁ := by
    have hm₀ := hm.1.le
    unfold A₀ A₁ originCA₀ originCA₁
    simp only [ite_true]
    positivity
  have hA₁ : 0 ≤ A₁ := by
    have hm₀ := hm.1.le
    unfold A₁ originCA₁
    simp only [ite_true]
    positivity
  have hPoly := positiveCTailPolynomial_nonneg ⟨hm.1.le,hm.2⟩ hδ hx
  have hdiff : p*(50/13)*Vb-p+(99/100)*δ-x ≤ p*(w-B) := by
    have hw' := mul_le_mul_of_nonneg_left hw hp.le
    nlinarith only [hw',hBu]
  have hscaled : 0 ≤ 2*x*(p*B)+(A₀*x+A₁)*(p*(w-B))-A₁*x*(p*r)+
        p*lowerEBound m δ-(8/5-(6/25)*m)*p*x := by
    have h₁ := mul_le_mul_of_nonneg_left hBl (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hx.1)
    have h₂ := mul_le_mul_of_nonneg_left hdiff hAw
    have h₃ := mul_le_mul_of_nonneg_left hr' (mul_nonneg hA₁ hx.1)
    change 0 ≤ 2*x*(p-δ-1/100+(99/100)*x)+(A₀*x+A₁)*(p*(50/13)*Vb-p+(99/100)*δ-x)-
      A₁*x+p*lowerEBound m δ-(8/5-(6/25)*m)*p*x at hPoly
    linarith only [hPoly,h₁,h₂,h₃]
  have hAx : A*x = A₀*x+A₁ := by
    unfold A A₀
    linear_combination A₁*hax
  rw [show r/a=r*x by dsimp [x]; ring, abs_of_nonneg hr₀]
  change 0 ≤ (2-A)*B+A*w-A₁*r+a*lowerEBound m δ-(8/5-(6/25)*m)
  apply nonneg_of_mul_nonneg_left _ (mul_pos hp (div_pos zero_lt_one ha'))
  calc
    _ = 2*x*(p*B)+(A*x)*(p*(w-B))-A₁*x*(p*r)+
        p*(a*x)*lowerEBound m δ-(8/5-(6/25)*m)*p*x := by ring
    _ ≥ 0 := by rw [hAx,hax,mul_one]; exact hscaled

theorem positiveUpperE_tail_pointwise {d : ℕ} {a m δ V : ℝ} (ha : 12 ≤ a)
    (hm : m ∈ Ioc (0 : ℝ) (1/2)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ 1/4) :
    let r := kernelRatio m a
    let j := curveJ m δ a
    let A₁ := originUpperEA₁ true m
    let A := originUpperEA₀ true m+a*A₁
    0 ≤ upperEBound m δ-(j-1/2)/a+A*(curveW d m V a-(1-j+r/a))-A₁*|r| := by
  intro r j A₁ A
  let p := 1-m
  let δ₀ := (2-m)/3
  let t := 1/(Real.exp a-1)
  let B := 1-j+r/a
  have hp : 0 < p := by dsimp [p]; linarith only [hm.2]
  have ha' : 0 < a := by linarith only [ha]
  have ⟨hr₁,hr₂⟩ := positiveTailRatio_scaled_bounds hm ha
  change 99/100 ≤ p*r at hr₁
  change p*r ≤ 1 at hr₂
  have hr₀ : 0 ≤ r := nonneg_of_mul_nonneg_left (by linarith only [hr₁]) hp
  have hr : r ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ p by dsimp [p]; linarith only [hm.2]) hr₀
    linarith only [h,hr₂]
  have hδ₀ : δ₀ ≤ δ := hδ.1
  have hδ₀' : δ₀ ≤ p := by dsimp [δ₀,p]; linarith only [hm.2]
  have ht : t ∈ Icc 0 (1/100) := positiveTail_reciprocal_exp_bound ha
  have hj₀ : 0 ≤ j := mul_nonneg hr₀
    (add_nonneg (by linarith only [hδ.1,hm.2]) ht.1)
  have hj : j ≤ 51/50+2*(δ-δ₀) := by
    have h₀ := (mul_le_mul_of_nonneg_left hδ₀' hr₀).trans (by simpa only [mul_comm] using hr₂)
    have h₁ := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hδ₀)
    have h₂ := mul_le_mul hr ht.2 ht.1 (by norm_num)
    change r*(δ+t) ≤ _
    nlinarith only [h₀,h₁,h₂]
  have heta : (j-1/2)/a ≤ upperEBound m δ := by
    have hEu : (2/25 : ℝ)+(δ-δ₀)/2 = upperEBound m δ := by unfold upperEBound δ₀; ring
    have hEu₀ : 0 ≤ upperEBound m δ := by linarith only [hEu,hδ₀]
    apply (div_le_iff₀ ha').mpr
    have h := mul_le_mul_of_nonneg_right ha hEu₀
    nlinarith only [h,hj,hEu,hδ₀]
  have hV₀ : 1 ≤ lowerEOriginVariance m δ := by
    have h := mul_nonneg (sub_nonneg.mpr hδ.1) hp.le
    unfold lowerEOriginVariance
    dsimp [p] at h
    nlinarith only [h,sq_nonneg (m-1/2),hm.2]
  have hw : (50/13 : ℝ) ≤ curveW d m V a := by
    have h := positiveTail_weight_lower hm.2 ha (zero_le_one.trans hV₀) hV hcap
    have h₁ : (50/13 : ℝ) ≤ (50/13)*lowerEOriginVariance m δ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hV₀ (by norm_num : (0 : ℝ) ≤ 50/13)
    exact h₁.trans h
  have hB : B ≤ 7/6 := by
    have h := (div_le_iff₀ ha').mpr (show r ≤ (1/6)*a by linarith only [hr,ha])
    unfold B
    linarith only [hj₀,h]
  have hW : (5/2 : ℝ) ≤ curveW d m V a-B := by linarith only [hw,hB]
  have hA₁ : 0 ≤ A₁ := by
    unfold A₁ originUpperEA₁
    simp only [ite_true]
    linarith only [hm.2]
  have hA : 12*A₁ ≤ A := by
    have h := mul_le_mul_of_nonneg_right ha hA₁
    have hm₀ := hm.1.le
    have h₀ : 0 ≤ originUpperEA₀ true m := by unfold originUpperEA₀; simp only [ite_true]; positivity
    unfold A
    linarith only [h,h₀]
  have hp₀ : 0 ≤ A := (mul_nonneg (by norm_num) hA₁).trans hA
  have hprod := mul_le_mul hA hW (by norm_num) hp₀
  rw [abs_of_nonneg hr₀]
  change 0 ≤ upperEBound m δ-(j-1/2)/a+A*(curveW d m V a-B)-A₁*r
  nlinarith only [hprod,heta,mul_le_mul_of_nonneg_left hr hA₁,hA₁]
end Chord.AnalyticKernel
