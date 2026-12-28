module

public import Chord.ChordNegativeLowerETailFirstBand
public import Chord.PackedCompactNegativeEC

@[expose] public section

/-! Scaled ratio and weight bounds on the negative tail with a
positive lower endpoint for the mean. -/

open Set

namespace Chord.AnalyticKernel

theorem negative_tail_exp_upper {a m l Q : ℝ} (ha : 16 ≤ a) (hl : 0 ≤ l) (hm : l ≤ m)
    (hQ : 0 < Q)
    (hcheck : 1/Q ≤ ∑ j ∈ Finset.range 16, (16*l)^j/j.factorial) :
    Real.exp (-(m*a)) ≤ Q := by
  have ha' : 0 ≤ a := by linarith only [ha]
  have h := hcheck.trans (Real.sum_le_exp_of_nonneg (mul_nonneg (by norm_num) hl) 16)
  have hbound := h.trans (Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul hm ha (by norm_num) (hl.trans hm)] : 16*l ≤ m*a))
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) hQ).mpr (by simpa only [one_div] using hbound)

theorem negative_tail_weight_of_mean_bounds {d : ℕ} {a m δ V ν l u F Q e : ℝ}
    (ha : 16 ≤ a) (hm : m ∈ Ioc 0 (1/2)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ ν)
    (hν : 0 ≤ ν) (hF : 1 ≤ F) (hνF : ν ≤ F*m*(1-m))
    (hl : 0 ≤ l) (hlm : l ≤ m) (hmu : m ≤ u) (hu : u ≤ 1/2)
    (hQ : 0 ≤ Q) (hq : Real.exp (-(m*a)) ≤ Q)
    (he : 0 ≤ e) (heF : e*F ≤ (100/101)^2*(1+(109/212)*l^2/(1-l))) :
    let s := -a
    let R := kernelRatio m s
    let r := |R|
    let x := 1/a
    let y := 1/(1-Real.exp (-a))
    let j := curveJ m δ s
    R/s = r*x ∧ j = r*(y-δ) ∧
    x ∈ Icc 0 (1/16) ∧ a*x = 1 ∧ y ∈ Icc 1 (101/100) ∧
    1-Q/(1-u) ≤ m*r ∧ (e*(1+δ))*r ≤ curveW d m V s := by
  let s := -a
  let R := kernelRatio m s
  let Y := 1-Real.exp (-a)
  let q := Real.exp (-(m*a))
  let K := psi a m-Y
  let p := 1-m
  let r := K/(p*Y)
  let Vb := lowerEOriginVariance m δ
  have ha' : 0 < a := by linarith only [ha]
  have hm' : m < 1 := by linarith only [hm.2]
  have hp : 0 < p := sub_pos.mpr hm'
  have hY : Y ∈ Icc (100/101) 1 := by
    have h := exp_neg_le_three_eighths_pow (n := 16) (by exact_mod_cast ha)
    norm_num at h
    exact ⟨by unfold Y; linarith only [h],by unfold Y; linarith only [Real.exp_pos (-a)]⟩
  have hY₀ : 0 < Y := (by norm_num : (0 : ℝ) < 100/101).trans_le hY.1
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hm.1.le ha'.le])
  have hK : K = p*q*g m s := by
    have h := compact_scaled_g_neg hm'.ne a
    rw [neg_mul] at h
    change q*g m s = K/p at h
    rw [mul_assoc, mul_comm p]
    exact ((div_eq_iff hp.ne').mp h.symm)
  have hK' : K = p * Real.exp (-(m*a))*g m (-a) := hK
  obtain ⟨hK₀,_,hR,hdiv,hj⟩ := compact_kernel_inputs false (δ := δ) ha' hm' hK'
  change |R| = r at hR
  have hr : 0 < r := div_pos hK₀ (mul_pos hp hY₀)
  have hdiv' : R/s = r*(1/a) := by
    change R/s = K/((1-m)*a*Y) at hdiv
    rw [hdiv]
    unfold r p
    field_simp [ha'.ne',sub_ne_zero.mpr hm'.ne.symm,hY₀.ne']
  have hj' : curveJ m δ s = r*(1/Y-δ) := by
    change curveJ m δ s = K*(1-δ*Y)/((1-m)*Y^2) at hj
    rw [hj]
    unfold r p
    field_simp [sub_ne_zero.mpr hm'.ne.symm,hY₀.ne']
  have heq : m*r*p*Y = 1-q-m*Y := by
    have hKp : r*p*Y = psi a m-Y := by unfold r K; field_simp [hp.ne',hY₀.ne']
    have hψ : m*psi a m = 1-q := by simpa only [q,neg_mul] using mean_mul_psi a m
    linear_combination m*hKp+hψ
  have hPU : 0 < 1-u := by linarith only [hu]
  have hrel : 1-Q/(1-u) ≤ m*r := by
    have hY' : (1-q) ≤ (1-q)/Y :=
      (le_div_iff₀ hY₀).mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hq₁) (sub_nonneg.mpr hY.2)])
    have hrp : p*(m*r) = (1-q)/Y-m := by
      field_simp [hY₀.ne']
      linear_combination heq
    have hq' : q/p ≤ Q/(1-u) := by
      exact (div_le_div_of_nonneg_left hq₀.le hPU (by unfold p; linarith only [hmu])).trans
        (div_le_div_of_nonneg_right hq hPU.le)
    have hodd : 1-q/p ≤ m*r := by
      apply (mul_le_mul_iff_of_pos_left hp).mp
      rw [mul_sub,mul_one,mul_comm p (q/p),div_mul_cancel₀ _ hp.ne']
      unfold p at hrp
      dsimp [p]
      linarith only [hrp,hY']
    linarith only [hodd,hq']
  have hDp : 0 < q/Y+ν*r := add_pos_of_pos_of_nonneg (div_pos hq₀ hY₀) (mul_nonneg hν hr.le)
  have hD : q/Y+ν*r ≤ F*(1-m*Y)/Y := by
    apply (le_div_iff₀ hY₀).mpr
    have hN := mul_le_mul_of_nonneg_right hνF (mul_nonneg hr.le hY₀.le)
    have hQF := mul_nonneg (sub_nonneg.mpr hF) hq₀.le
    have hL : (q/Y+ν*r)*Y = q+ν*(r*Y) := by
      rw [add_mul,div_mul_cancel₀ _ hY₀.ne',mul_assoc]
    rw [hL]
    dsimp [p] at heq
    nlinarith only [hN,hQF,congrArg (fun z : ℝ => F*z) heq]
  have hdl : 0 < 1+δ := by linarith only [hδ.1,hm.2]
  have hVm : 0 ≤ Vb := by unfold Vb lowerEOriginVariance; positivity
  have hlo : 0 < 1-l := by linarith only [hlm,hm.2]
  have hf' : l^2/(1-l) ≤ m^2/p := by
    have h := pow_le_pow_left₀ hl hlm 2
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hp (by unfold p; linarith only [hlm])).trans
      (div_le_div_of_nonneg_right h hp.le)
  have hU : e*F ≤ Y^2*(1+(109/212)*m^2/p) := by
    apply heF.trans
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hY.1 2)
      (add_le_add_right (by
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hf' (by norm_num : (0 : ℝ) ≤ 109/212)) 1)
      (by positivity) (sq_nonneg Y)
  have hP : Y*(1-m*Y) ≤ p := by
    have hab : 0 ≤ 1-m*(1+Y) := by
      have hs := mul_le_mul_of_nonneg_left hY.2 hm.1.le
      linarith only [hs,hm.2]
    have h := mul_nonneg (sub_nonneg.mpr hY.2) hab
    unfold p
    nlinarith only [h]
  have hE : e*(q/Y+ν*r) ≤ p+(109/212)*m^2 := by
    have hs := mul_le_mul_of_nonneg_left hD he
    have hPY : 0 ≤ (1-m*Y)/Y := by
      have hz := mul_le_mul_of_nonneg_left hY.2 hm.1.le
      exact div_nonneg (by linarith only [hz,hm.2]) hY₀.le
    have ht := mul_le_mul_of_nonneg_right hU hPY
    have hz := mul_le_mul_of_nonneg_right hP (show 0 ≤ 1+(109/212)*m^2/p by positivity)
    apply hs.trans
    calc
      e*(F*(1-m*Y)/Y) = (e*F)*((1-m*Y)/Y) := by ring
      _ ≤ _ := ht
      _ = Y*(1-m*Y)*(1+(109/212)*m^2/p) := by field_simp [hY₀.ne']
      _ ≤ p*(1+(109/212)*m^2/p) := hz
      _ = p+(109/212)*m^2 := by field_simp [hp.ne']
  have hVbig : (1+δ)*(p+(109/212)*m^2) ≤ Vb := by
    have hs := mul_le_mul_of_nonneg_right hδ.2 (sq_nonneg m)
    unfold Vb lowerEOriginVariance p
    nlinarith only [hs]
  have hL : Vb*r/(q/Y+ν*r) ≤ curveW d m V s := by
    have hw := (compact_finite_scaledW_lower (d := d) (s := s) hp hq₀ hν hVm hV hcap hK).2
    have ht : Vb*r/(q/Y+ν*r) = Vb*K/(p*q+ν*K) := by
      unfold r
      field_simp [hp.ne',hY₀.ne']
    exact ht.le.trans hw
  have hW : (e*(1+δ))*r ≤ curveW d m V s := by
    apply ((le_div_iff₀ hDp).mpr ?_).trans hL
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE hdl.le) hr.le
    have h' := mul_le_mul_of_nonneg_right hVbig hr.le
    nlinarith only [h,h']
  have hy : 1/Y ∈ Icc 1 (101/100) :=
    ⟨(le_div_iff₀ hY₀).mpr (by linarith only [hY.2]),(div_le_iff₀ hY₀).mpr (by linarith only [hY.1])⟩
  have hx : 1/a ∈ Icc (0 : ℝ) (1/16) :=
    ⟨by positivity,(div_le_div_iff_of_pos_left (by norm_num) ha' (by norm_num)).mpr ha⟩
  dsimp only
  rw [show |kernelRatio m (-a)| = r from hR]
  exact ⟨hdiv',hj',hx,by field_simp,hy,hrel,hW⟩

end Chord.AnalyticKernel
