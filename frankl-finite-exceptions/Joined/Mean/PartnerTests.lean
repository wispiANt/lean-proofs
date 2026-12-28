module

public import Joined.Mean.PairPointwise
public import Joined.Mean.PartnerGauss
public import Joined.Mean.RowPays

@[expose] public section

/-! The functions of the partner score which occur in the comparison for a pair are smooth with
bounds depending on `δ` only, and the odd functions of the own score are smooth with absolute bounds. -/

open Window Window.Pairs WindowLong
open scoped NNReal

namespace WindowMean

variable {θ : ℝ → ℝ} {D : ℝ}

/-- The share of a row relative to the largest value of `rowPart`. -/
noncomputable def nearTest (θ H : ℝ → ℝ) (δ x y : ℝ) : ℝ :=
  if 4*δ ≤ |x| then Real.exp (24*(1+|x|))*(nearCut θ x y*H (x-y)) else 0

theorem near_jet (hD : 1 ≤ D) (hθ : Jet D (fun x => if |x| ≤ 3 then 1 else 0) θ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/20) {c : ℝ} (hc : 1 ≤ c) {H : ℝ → ℝ}
    (hH : Jet (400*25^3) (fun t => Real.exp (-(c*t^2/5))) H) (x : ℝ) :
    Jet (8*(D*(9/δ)^3*(400*25^3*1^3))*Real.exp 1700) (fun _ => 1) (nearTest θ H δ x) := by
  have hM : 1 ≤ 9/δ := by rw [le_div_iff₀ hδ]; linarith
  by_cases hx : 4*δ ≤ |x|
  swap
  · have : nearTest θ H δ x = fun _ => 0 := by funext y; unfold nearTest; rw [ite_eq_right hx]
    rw [this]
    refine (Jet.const 0).mono fun _ => ?_
    simp only [abs_zero,zero_mul]; positivity
  have hx₀ : 0 < |x| := by linarith
  have h₁ := hθ.affine (9/|x|) 0 hM (by
    rw [abs_of_pos (by positivity)]; gcongr; linarith)
  have h₂ := hH.affine (-1) x le_rfl (by norm_num)
  have h₃ := (h₁.mul h₂).const_mul (Real.exp (24*(1+|x|)))
  have e : nearTest θ H δ x = fun y => Real.exp (24*(1+|x|))*(θ (9/|x| *y+0)*H (-1*y+x)) := by
    funext y
    unfold nearTest nearCut
    rw [ite_eq_left hx]
    congr 3 <;> ring_nf
  rw [e]
  refine h₃.mono fun y => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  have key : Real.exp (24*(1+|x|))*((if |9/|x| *y+0| ≤ 3 then 1 else 0)*
      Real.exp (-(c*(-1*y+x)^2/5))) ≤ Real.exp 1700 := by
    split_ifs with hy
    · rw [one_mul,← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hy' : 3*|y| ≤ |x| := by
        rw [add_zero,abs_mul,abs_div,abs_abs] at hy
        norm_num at hy
        rw [div_mul_eq_mul_div,div_le_iff₀ hx₀] at hy; linarith
      have hty : |x| ≤ 3/2*|x-y| := by linarith [abs_sub_abs_le_abs_sub x y]
      have e₁ : 1/5*(x-y)^2 ≤ c*(1/5*(x-y)^2) := le_mul_of_one_le_left (by positivity) hc
      have e₂ := quad_exp (p := 1/5) (by norm_num) 36 |x-y|
      rw [sq_abs] at e₂
      norm_num at e₂
      have e₃ : (-1*y+x)^2 = (x-y)^2 := by ring
      rw [e₃]; linarith
    · simp [(Real.exp_pos _).le]
  have h₀ : 0 ≤ 8*(D*(9/δ)^3*(400*25^3*1^3)) := by positivity
  calc _ = 8*(D*(9/δ)^3*(400*25^3*1^3))*(Real.exp (24*(1+|x|))*((if |9/|x| *y+0| ≤ 3 then 1 else 0)*
      Real.exp (-(c*(-1*y+x)^2/5)))) := by ring
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left key h₀

theorem far_jet (hθ : Jet D (fun _ => 1) (fun x => 1-θ x)) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/20) (x : ℝ) :
    Jet (D*(9/δ)^3) (fun _ => 1) (farCut θ δ x) := by
  have hM : 1 ≤ 9/δ := by rw [le_div_iff₀ hδ]; linarith
  have hm : 0 < max δ |x| := lt_max_of_lt_left hδ
  have h := hθ.affine (1/max δ |x|) 0 hM (by
    rw [abs_of_pos (by positivity)]
    exact div_le_div₀ (by norm_num) (by norm_num) hδ (le_max_left _ _))
  have e : farCut θ δ x = fun y => 1-θ (1/max δ |x| *y+0) := by
    funext y; unfold farCut; congr 2; ring
  rw [e]; exact h

theorem tie_jet (hD : 1 ≤ D) (hθ : Jet D (fun _ => 1) (fun x => 1-θ x)) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/20) (x : ℝ) :
    Jet (D*(9/δ)^3) (fun _ => 1) (tieCut θ δ x) := by
  have hM : 1 ≤ 9/δ := by rw [le_div_iff₀ hδ]; linarith
  by_cases hx : |x| < 2*δ
  · have e : tieCut θ δ x = fun _ => 1 := by funext y; unfold tieCut; rw [ite_eq_left hx]
    rw [e]
    refine (Jet.const 1).mono fun _ => ?_
    rw [abs_one]
    have : 1 ≤ (9/δ)^3 := one_le_pow₀ hM
    nlinarith
  have hx₀ : 0 < |x| := by linarith
  have h := hθ.affine (6/|x|) 0 hM (by
    rw [abs_of_pos (by positivity)]
    exact div_le_div₀ (by norm_num) (by norm_num) hδ (by linarith))
  have e : tieCut θ δ x = fun y => 1-θ (6/|x| *y+0) := by
    funext y; unfold tieCut; rw [ite_eq_right hx]; congr 2; ring
  rw [e]; exact h

/-- The primitive of `φ` is an odd test function up to a constant. -/
theorem prim_test {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 6) : SmoothTest (fun x => gaussPrim c x/(100*6^3)) ∧
    LipschitzWith 1 (fun x => gaussPrim c x/(100*6^3)) ∧ Function.Odd (fun x => gaussPrim c x/(100*6^3)) := by
  obtain ⟨f₁,f₂,f₃,h⟩ := gauss_jet (Q := 6) (by norm_num) c (by linarith) hc'
  have hw (t : ℝ) : 100*6^3*Real.exp (-(c*t^2)/4) ≤ 100*6^3 := by
    refine mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr ?_)
    have := mul_nonneg (by linarith : 0 ≤ c) (sq_nonneg t); linarith
  have hb {u t : ℝ} (hu : |u| ≤ 100*6^3*Real.exp (-(c*t^2)/4)) : |u/(100*6^3)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 100*6^3),div_le_one (by norm_num)]
    exact hu.trans (hw t)
  have hd (x : ℝ) : HasDerivAt (gaussPrim c) (gauss c x) x :=
    intervalIntegral.integral_hasDerivAt_right ((gauss_continuous c).intervalIntegrable _ _)
      ((gauss_continuous c).stronglyMeasurableAtFilter _ _) (gauss_continuous c).continuousAt
  have hd' (x : ℝ) := (hd x).div_const (100*6^3)
  refine ⟨⟨_,_,_,fun x => ⟨hd' x,(h x).1.div_const _,(h x).2.1.div_const _,hb (h x).2.2.2.2.1,
    hb (h x).2.2.2.2.2.1⟩⟩,?_,fun x => ?_⟩
  · refine lipschitzWith_of_nnNorm_deriv_le (fun x => (hd' x).differentiableAt) fun x => ?_
    rw [(hd' x).deriv,← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs]
    exact hb (h x).2.2.2.1
  · have : gaussPrim c (-x) = -gaussPrim c x := by
      unfold gaussPrim
      have h₁ := intervalIntegral.integral_comp_neg (a := 0) (b := x) (gauss c)
      have h₂ : (fun t => gauss c (-t)) = gauss c := by funext t; unfold gauss; rw [neg_sq]
      rw [neg_zero] at h₁
      rw [intervalIntegral.integral_symm,← h₁]
      simp only [show ∀ t, gauss c (-t) = gauss c t from fun t => congrFun h₂ t]
    beta_reduce; rw [this,neg_div]

/-- The score times the tilt is an odd test function up to a constant. -/
theorem score_test {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 24) {v : ℝ≥0} (hv : q*(v:ℝ) ≤ 1/32) :
    SmoothTest (fun x => x*normalizedTilt q v x/(10^4*24^3)) ∧
    LipschitzWith 1 (fun x => x*normalizedTilt q v x/(10^4*24^3)) ∧
    Function.Odd (fun x => x*normalizedTilt q v x/(10^4*24^3)) := by
  have hv₀ : 0 ≤ q*(v:ℝ) := mul_nonneg (by linarith) v.coe_nonneg
  have hs : Real.sqrt (1+q*(v:ℝ)) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have h₁ : Jet 1 (fun x => 1+|x|) (fun x : ℝ => x) := ⟨fun _ => 1,fun _ => 0,fun _ => 0,fun x =>
    ⟨hasDerivAt_id x,hasDerivAt_const _ _,hasDerivAt_const _ _,by linarith,
      by rw [abs_one]; linarith [abs_nonneg x],by rw [abs_zero]; positivity,
      by rw [abs_zero]; positivity⟩⟩
  have h₂ := (gauss_jet (Q := 24) (by norm_num) q (by linarith) hq').const_mul (Real.sqrt (1+q*(v:ℝ)))
  have h := h₁.mul h₂
  obtain ⟨a₁,a₂⟩ := h.test (M := 10^4*24^3) (by norm_num) fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h₃ : (1+|x|)*Real.exp (-(q*x^2)/4) ≤ 4 := by
      have e₁ : 1+|x| ≤ 4*Real.exp (x^2/4) := by
        have := Real.add_one_le_exp (x^2/4)
        have := sq_nonneg (|x|-1); have := sq_abs x
        nlinarith
      calc _ ≤ 4*Real.exp (x^2/4)*Real.exp (-(q*x^2)/4) := by gcongr
        _ = 4*Real.exp (x^2/4+-(q*x^2)/4) := by rw [Real.exp_add]; ring
        _ ≤ 4*1 := by
          gcongr
          refine Real.exp_le_one_iff.mpr ?_
          have := mul_le_mul_of_nonneg_right hq (sq_nonneg x); linarith
        _ = 4 := by ring
    calc _ = 8*(Real.sqrt (1+q*(v:ℝ))*(100*24^3))*((1+|x|)*Real.exp (-(q*x^2)/4)) := by ring
      _ ≤ 8*(2*(100*24^3))*4 := by gcongr
      _ ≤ _ := by norm_num
  have e : (fun x => x*(Real.sqrt (1+q*(v:ℝ))*Real.exp (-(q*x^2)/2))/(10^4*24^3)) =
      fun x => x*normalizedTilt q v x/(10^4*24^3) := rfl
  rw [e] at a₁ a₂
  refine ⟨a₁,a₂,fun x => ?_⟩
  simp only [normalizedTilt,neg_sq]; ring

end WindowMean
