module

public import Joined.Mean.RowPays

@[expose] public section

/-! The remainder of one row against the Gaussian average of its share, for all scores and
errors, with the losses on the scale of (33.1). -/

open WindowLong Window Window.Pairs MeasureTheory
open scoped NNReal

namespace WindowMean

variable {θ : ℝ → ℝ}

theorem cut_facts (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hθc : Continuous θ) (δ x : ℝ) :
    (∀ y, 0 ≤ farCut θ δ x y ∧ farCut θ δ x y ≤ 1) ∧ Continuous (farCut θ δ x) ∧
    (∀ y, 0 ≤ tieCut θ δ x y ∧ tieCut θ δ x y ≤ 1) ∧ Continuous (tieCut θ δ x) := by
  refine ⟨fun y => ?_,by unfold farCut; fun_prop,fun y => ?_,?_⟩
  · unfold farCut; constructor <;> linarith [(hθ (y/max δ |x|)).1,(hθ (y/max δ |x|)).2]
  · unfold tieCut
    split_ifs <;> constructor <;> linarith [(hθ (6*(y/|x|))).1,(hθ (6*(y/|x|))).2]
  · unfold tieCut; split_ifs <;> fun_prop

/-- The share of a row as a combination of three functions of the partner score. -/
theorem partner_rowTake (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hθc : Continuous θ) {H : ℝ → ℝ}
    (hHc : Continuous H) (hH : ∀ t, |H t| ≤ 2) (σ a c δ K ε K₂ x e : ℝ) :
    partnerMean σ a x (rowTake θ H c δ K ε K₂ x e) =
      rowPart c δ x e*partnerMean σ a x (fun y => nearCut θ x y*H (x-y)) -
      (if |e| ≤ 3*δ then e^2 else 0)*(8*K*Real.exp 80000*lineWeight c (6+c) x*
        partnerMean σ a x (farCut θ δ x)+4*ε*partnerMean σ a x (tieCut θ δ x)) -
      (if |e| ≤ 3*δ then 0 else K₂) := by
  obtain ⟨f₁,f₂,t₁,t₂⟩ := cut_facts hθ hθc δ x
  have hnc : Continuous fun y => nearCut θ x y*H (x-y) := by unfold nearCut; fun_prop
  have hn (y : ℝ) : |nearCut θ x y*H (x-y)| ≤ 1*2 := by
    have h₁ : |nearCut θ x y| ≤ 1 := by
      unfold nearCut; rw [abs_of_nonneg (hθ _).1]; exact (hθ _).2
    rw [abs_mul]
    exact mul_le_mul h₁ (hH _) (abs_nonneg _) zero_le_one
  have i₁ := (partner_integrable hnc hn σ (-a*x)).const_mul (rowPart c δ x e)
  have i₂ := (partner_integrable f₂ (M := 1) (fun y => by rw [abs_of_nonneg (f₁ y).1]; exact (f₁ y).2)
    σ (-a*x)).const_mul ((if |e| ≤ 3*δ then e^2 else 0)*(8*K*Real.exp 80000*lineWeight c (6+c) x))
  have i₃ := (partner_integrable t₂ (M := 1) (fun y => by rw [abs_of_nonneg (t₁ y).1]; exact (t₁ y).2)
    σ (-a*x)).const_mul ((if |e| ≤ 3*δ then e^2 else 0)*(4*ε))
  have h : partnerMean σ a x (rowTake θ H c δ K ε K₂ x e) = ∫ z,
      ((rowPart c δ x e*(nearCut θ x (-a*x+σ*z)*H (x-(-a*x+σ*z))) -
        ((if |e| ≤ 3*δ then e^2 else 0)*(8*K*Real.exp 80000*lineWeight c (6+c) x))*
          farCut θ δ x (-a*x+σ*z)) -
        ((if |e| ≤ 3*δ then e^2 else 0)*(4*ε))*tieCut θ δ x (-a*x+σ*z)) -
        (if |e| ≤ 3*δ then 0 else K₂) ∂ProbabilityTheory.gaussianReal 0 1 := by
    unfold partnerMean gaussianMean rowTake
    congr 1; funext z; ring
  have j₁ := integral_sub ((i₁.sub i₂).sub i₃) (integrable_const (if |e| ≤ 3*δ then 0 else K₂))
  have j₂ := integral_sub (i₁.sub i₂) i₃
  have j₃ := integral_sub i₁ i₂
  simp only [Pi.sub_apply] at j₁ j₂ j₃
  rw [h,j₁,j₂,j₃,integral_const_mul,integral_const_mul,integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  unfold partnerMean gaussianMean
  ring

theorem lineWeight_near {c δ x : ℝ} (hc' : c ≤ 6) (hδ : 0 < δ) (hδ' : δ < 1/20)
    (hx : |x| ≤ 4*δ) : 1 ≤ 21*lineWeight c (6+c) x := by
  have h₁ : Real.exp (-3) ≤ lineWeight c (6+c) x := by
    refine Real.exp_le_exp.mpr ?_
    have h₂ : x^2 ≤ (1/5)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have h₃ : c*x^2 ≤ 6*(1/5)^2 := by gcongr
    have h₄ : (6+c)*|x| ≤ 12*(1/5) := by gcongr <;> linarith
    norm_num at h₃ h₄; linarith
  have h₂ : Real.exp 3 ≤ 21 := by
    have : Real.exp 3 = Real.exp 1^3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc _ ≤ (2.75:ℝ)^3 := by gcongr; linarith [Real.exp_one_lt_d9]
      _ ≤ 21 := by norm_num
  have h₃ : Real.exp 3*Real.exp (-3) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-3)]

/-- **One row.** `κ` is absolute; the bound for `v` depends on `δ` and `K` only. -/
theorem row_pays (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (h1 : ∀ x, |x| ≤ 2 → θ x = 1)
    (hθc : Continuous θ) {κ : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ 1/4)
    (hchoice : ∀ c : ℝ, 1 ≤ c → ∀ x : ℝ,
      4*κ*Real.exp (-(3*c*x^2/2)) ≤ 7/16/2*Real.exp (-(22*(1+|x|))))
    {δ K K₂ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/20) (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ (a c : ℝ) (v : ℝ≥0), 0 ≤ a → a ≤ 1/12 → 1 ≤ c → c ≤ 6 → (v:ℝ) ≤ v₀ →
      ∀ x e : ℝ, Real.sqrt (1+c*(v:ℝ))*taylorRest c x e ≤
        partnerMean (partnerScale a v) a x (rowTake θ (mixture a c κ v) c δ K δ K₂ x e) +
        2000*δ*(e^2*lineWeight c (6+c) x) +
        (K₂+2)/δ^2*(if 3*δ < |e| then e^2 else 0) := by
  obtain ⟨hL,-,hL₂⟩ := tailRate_bounds hδ
  set k := 8*K*Real.exp 80000 with hk
  have hk₀ : 0 ≤ k := by positivity
  set s := 4*(k+1)/δ^2 with hs
  have hs₀ : 0 < s := by positivity
  refine ⟨min (1/800) (min (1/(8*tailRate δ)) (δ/s)),by positivity,?_⟩
  intro a c v ha ha' hc hc' hv x e
  have hv₀ := v.coe_nonneg
  have hv₁ : (v:ℝ) ≤ 1/800 := hv.trans (min_le_left _ _)
  have hv₂ : tailRate δ*(v:ℝ) ≤ 1/8 := by
    have := (hv.trans (min_le_right _ _)).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hv₃ : s*(v:ℝ) ≤ δ := by
    have := (hv.trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [le_div_iff₀ hs₀] at this; linarith
  obtain ⟨-,-,hσv⟩ := partnerScale_sq ha ha' v
  obtain ⟨-,hH,-,-⟩ := contrast_mixture_bounds a c κ δ v ha (by linarith) (by linarith) hκ hκ'
    (by nlinarith)
  change ∀ t, contrastWeight a c v t/2 ≤ mixture a c κ v t ∧ 0 ≤ mixture a c κ v t ∧
    mixture a c κ v t ≤ 2 at hH
  have hHc : Continuous (mixture a c κ v) := by unfold mixture contrastWeight; fun_prop
  rw [partner_rowTake hθ hθc hHc (fun t => by rw [abs_of_nonneg (hH t).2.1]; exact (hH t).2.2),← hk]
  obtain ⟨f₁,f₂,t₁,t₂⟩ := cut_facts hθ hθc δ x
  set w := lineWeight c (6+c) x with hw
  have hw₀ : 0 < w := lineWeight_pos _ _ _
  have hS₀ := Real.sqrt_nonneg (1+c*(v:ℝ))
  have hS : Real.sqrt (1+c*(v:ℝ)) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  set S := Real.sqrt (1+c*(v:ℝ))
  have hfar : k*partnerMean (partnerScale a v) a x (farCut θ δ x) ≤ δ := by
    have h := partner_tail (σ := partnerScale a v) (a := a) (x := x) (u := δ) f₁ hs₀.le
      fun y hy => by
        have hm : 0 < max δ |x| := lt_max_of_lt_left hδ
        unfold farCut
        rw [h1,sub_self]
        rw [abs_div,abs_of_pos hm,div_le_iff₀ hm]
        have h₁ : |a*x| ≤ |x|/12 := by
          rw [abs_mul,abs_of_nonneg ha]
          have := mul_le_mul_of_nonneg_right ha' (abs_nonneg x); linarith
        have h₂ : |y| ≤ |y+a*x|+|a*x| := by simpa using abs_sub (y+a*x) (a*x)
        linarith [le_max_left δ |x|,le_max_right δ |x|]
    have h₁ : s^2*partnerScale a v^2/2-s*δ ≤ -(s*δ/2) := by
      have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hσv hs₀.le).trans hv₃) hs₀.le
      linarith
    have h₂ : Real.exp (-(s*δ/2)) ≤ δ/(2*(k+1)) := by
      have e₁ : s*δ/2 = 2*(k+1)/δ := by rw [hs]; field_simp; ring
      rw [e₁,Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by positivity),inv_div]
      linarith [Real.add_one_le_exp (2*(k+1)/δ)]
    calc _ ≤ k*(2*(δ/(2*(k+1)))) := by
          gcongr
          refine h.trans ?_
          gcongr
          exact (Real.exp_le_exp.mpr h₁).trans h₂
      _ = δ*(k/(k+1)) := by field_simp
      _ ≤ δ*1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = δ := mul_one _
  have htie : partnerMean (partnerScale a v) a x (tieCut θ δ x) ≤ 21*w := by
    by_cases hx : |x| < 2*δ
    · have : tieCut θ δ x = fun _ => 1 := by funext y; unfold tieCut; rw [ite_eq_left hx]
      rw [this]
      unfold partnerMean gaussianMean
      simp only [integral_const,probReal_univ,one_smul]
      exact lineWeight_near hc' hδ hδ' (by linarith)
    · have hx₀ : 0 < |x| := by linarith
      have h := scale_tail (σ := partnerScale a v) (a := a) (x := x) t₁ hL.le
        ((mul_le_mul_of_nonneg_left hσv hL.le).trans hv₂) fun y hy => by
          have := mean_shift_le ha ha' hy
          unfold tieCut
          rw [ite_eq_right hx,h1,sub_self]
          rw [abs_mul,abs_div,abs_abs]
          norm_num
          rw [← mul_div_assoc,div_le_iff₀ hx₀]; linarith
      have h₂ : Real.exp (-(tailRate δ*x^2/16)) ≤ w := by
        rw [hw]
        refine Real.exp_le_exp.mpr ?_
        have := hL₂ x (not_lt.mp hx)
        have e₁ : c*x^2 ≤ 6*x^2 := by gcongr
        have e₂ : (6+c)*|x| ≤ 12*|x| := by gcongr; linarith
        linarith
      linarith
  have hfar₀ : 0 ≤ partnerMean (partnerScale a v) a x (farCut θ δ x) := integral_nonneg fun z => (f₁ _).1
  have hw₂ : 0 ≤ e^2*w := by positivity
  by_cases he : |e| ≤ 3*δ
  swap
  · have he' := not_le.mp he
    have hz : rowPart c δ x e = 0 := by unfold rowPart; rw [ite_eq_right]; exact fun h => he h.1
    rw [hz,ite_eq_right he,ite_eq_right he,ite_eq_left he',zero_mul,zero_mul,sub_self,zero_sub]
    have hR : |taylorRest c x e| ≤ 2*|e| := by
      have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := e) (C := 1)
        (f := fun s => gauss c (x+s)-gauss c x) (fun s _ => by
          have := gauss_pos c (x+s); have := gauss_pos c x
          have := gauss_le_one (by linarith : 0 ≤ c) (x+s); have := gauss_le_one (by linarith : 0 ≤ c) x
          rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith)
      rw [← taylorRest_eq,sub_zero,Real.norm_eq_abs] at h₁
      linarith [abs_nonneg e]
    have h₁ : |e| ≤ e^2/(3*δ) := by
      rw [le_div_iff₀ (by positivity),← sq_abs e,sq]; gcongr
    have h₂ : 1 ≤ e^2/(9*δ^2) := by
      rw [le_div_iff₀ (by positivity),← sq_abs e]
      nlinarith [pow_le_pow_left₀ (by positivity) he'.le 2]
    have h₃ : S*taylorRest c x e ≤ 2*(2*|e|) := by
      calc _ ≤ S*(2*|e|) := by gcongr; exact (le_abs_self _).trans hR
        _ ≤ _ := by gcongr
    have h₄ : e^2/(3*δ) ≤ 1/3*(e^2/δ^2) := by
      rw [show 1/3*(e^2/δ^2) = e^2/(3*δ^2) by ring]
      gcongr
      nlinarith
    have h₅ : K₂ ≤ K₂*(e^2/δ^2) := by
      refine le_mul_of_one_le_right hK₂ (h₂.trans ?_)
      gcongr; nlinarith [sq_nonneg δ]
    have h₆ : 0 ≤ e^2/δ^2 := by positivity
    have e₁ : (K₂+2)/δ^2*e^2 = K₂*(e^2/δ^2)+2*(e^2/δ^2) := by ring
    rw [e₁]
    have : 0 ≤ 2000*δ*(e^2*w) := by positivity
    linarith
  rw [ite_eq_left he,ite_eq_left he,ite_eq_right (not_lt.mpr he),mul_zero,add_zero,sub_zero]
  have hcost : e^2*(k*w*partnerMean (partnerScale a v) a x (farCut θ δ x)+
      4*δ*partnerMean (partnerScale a v) a x (tieCut θ δ x)) ≤ 85*δ*(e^2*w) := by
    have h₁ := mul_le_mul_of_nonneg_left hfar hw₂
    have h₂ := mul_le_mul_of_nonneg_left htie (by positivity : 0 ≤ 4*δ*e^2)
    linarith
  have hpos : 0 ≤ partnerMean (partnerScale a v) a x (fun y => nearCut θ x y*mixture a c κ v (x-y)) :=
    integral_nonneg fun z => mul_nonneg (hθ _).1 (hH _).2.1
  by_cases hx : 4*δ ≤ |x|
  · have hn := near_mass hκ hκ' hchoice hθ h1 hθc hδ ha ha' hc hc' (by linarith) hv₂ hx
    have hg := gauss_pos c x
    have hr : S*taylorRest c x e ≤ rowPart c δ x e*
        partnerMean (partnerScale a v) a x (fun y => nearCut θ x y*mixture a c κ v (x-y)) := by
      unfold rowPart
      rw [ite_eq_left ⟨he,hx⟩]
      have hq : 0 ≤ max (taylorRest c x e) 0/gauss c x := by positivity
      calc S*taylorRest c x e ≤ S*max (taylorRest c x e) 0 := by gcongr; exact le_max_left _ _
        _ = max (taylorRest c x e) 0/gauss c x*(S*gauss c x) := by field_simp
        _ ≤ max (taylorRest c x e) 0/gauss c x*((1+rowMargin x)*partnerMean (partnerScale a v) a x
            (fun y => nearCut θ x y*mixture a c κ v (x-y))) := mul_le_mul_of_nonneg_left hn hq
        _ = _ := by ring
    have : 0 ≤ δ*(e^2*w) := by positivity
    linarith
  · have hz : rowPart c δ x e = 0 := by unfold rowPart; rw [ite_eq_right]; exact fun h => hx h.2
    rw [hz,zero_mul]
    have h₁ := rest_near_zero (by linarith : 0 ≤ c) (not_le.mp hx).le he
    have h₂ := lineWeight_near hc' hδ hδ' (not_le.mp hx).le
    have h₃ : S*taylorRest c x e ≤ 2*(7*6*δ*e^2) := by
      calc _ ≤ S*(7*c*δ*e^2) := by gcongr; exact (le_abs_self _).trans h₁
        _ ≤ _ := by gcongr
    rw [← hw] at h₂
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 84*δ*e^2)
    have : 0 ≤ δ*(e^2*w) := by positivity
    linarith

end WindowMean
