module

public import Joined.Long.TransferInstances
public import Joined.Mean.PairPointwise
public import Joined.Mean.PartnerGauss

@[expose] public section

/-! The Gaussian average of the share of one row pays for its Taylor remainder (§33.2). The
constant `κ` is absolute, `v₀` depends on `δ` only, and the loss `2000 δ` is on the scale of
(33.1). -/

open WindowLong Window Window.Pairs MeasureTheory
open scoped NNReal

namespace WindowMean

variable {θ : ℝ → ℝ}

/-- The weight of the first trial. -/
noncomputable def mixture (a c κ : ℝ) (v : ℝ≥0) (t : ℝ) : ℝ :=
  contrastWeight a c v t-κ*contrastWeight a (4*c) v t

noncomputable def tailRate (δ : ℝ) : ℝ := 16*(3+24/(4*δ)+26/(16*δ^2))

theorem tailRate_bounds {δ : ℝ} (hδ : 0 < δ) : 0 < tailRate δ ∧
    (∀ x : ℝ, 4*δ ≤ |x| → 26+24*|x|+3*x^2 ≤ tailRate δ*x^2/16) ∧
    ∀ x : ℝ, 2*δ ≤ |x| → 12*|x|+3*x^2 ≤ tailRate δ*x^2/16 := by
  have e (x : ℝ) : tailRate δ*x^2/16 = 3*x^2+24*(x^2/(4*δ))+26*(x^2/(16*δ^2)) := by
    unfold tailRate; field_simp
  refine ⟨by unfold tailRate; positivity,fun x hx => ?_,fun x hx => ?_⟩
  · have h₁ : |x| ≤ x^2/(4*δ) := by
      rw [le_div_iff₀ (by positivity),← sq_abs x,sq]; gcongr
    have h₂ : 1 ≤ x^2/(16*δ^2) := by
      rw [le_div_iff₀ (by positivity),← sq_abs x]
      nlinarith [pow_le_pow_left₀ (by positivity) hx 2]
    rw [e]; linarith
  · have h₁ : |x| ≤ 2*(x^2/(4*δ)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),← sq_abs x,sq]
      nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg x)]
    have h₂ : 0 ≤ x^2/(16*δ^2) := by positivity
    rw [e]; linarith

/-- A cut which vanishes near the mean on the scale of the score. -/
theorem scale_tail {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) {σ a x L : ℝ} (hL : 0 ≤ L)
    (hσ : L*σ^2 ≤ 1/8) (hz : ∀ y, |y+a*x| < |x|/8 → f y = 0) :
    partnerMean σ a x f ≤ 2*Real.exp (-(L*x^2/16)) := by
  refine (partner_tail hf (s := L*|x|) (by positivity) hz).trans ?_
  gcongr
  have : (L*|x|)^2*σ^2/2 ≤ L*x^2/16 := by
    rw [mul_pow,sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ L*x^2)]
  have e : L * |x| * (|x|/8) = L*x^2/8 := by rw [← sq_abs x]; ring
  linarith

theorem mean_shift_le {a x y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/12) (h : |y+a*x| < |x|/8) :
    |y| ≤ 5*|x|/24 := by
  have h₁ : |a*x| ≤ |x|/12 := by
    rw [abs_mul,abs_of_nonneg ha]; nlinarith [mul_le_mul_of_nonneg_right ha' (abs_nonneg x)]
  have : |y| ≤ |y+a*x|+|a*x| := by simpa using abs_sub (y+a*x) (a*x)
  linarith

/-- The mass which the near partners keep, with the spare factor `1 + margin`. -/
theorem near_mass {κ : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ 1/4)
    (hchoice : ∀ c : ℝ, 1 ≤ c → ∀ x : ℝ,
      4*κ*Real.exp (-(3*c*x^2/2)) ≤ 7/16/2*Real.exp (-(22*(1+|x|))))
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (h1 : ∀ x, |x| ≤ 2 → θ x = 1) (hθc : Continuous θ)
    {δ a c : ℝ} {v : ℝ≥0} (hδ : 0 < δ) (ha : 0 ≤ a) (ha' : a ≤ 1/12) (hc : 1 ≤ c) (hc' : c ≤ 6)
    (hv : 24*(v:ℝ) ≤ 1/32) (hσ : tailRate δ*(v:ℝ) ≤ 1/8) {x : ℝ} (hx : 4*δ ≤ |x|) :
    normalizedTilt c v x ≤ (1+rowMargin x)*
      partnerMean (partnerScale a v) a x (fun y => nearCut θ x y*mixture a c κ v (x-y)) := by
  obtain ⟨hL,hL₁,-⟩ := tailRate_bounds hδ
  obtain ⟨-,-,hσv⟩ := partnerScale_sq ha ha' v
  have hv₀ := v.coe_nonneg
  have hx₀ : 0 < |x| := by linarith
  obtain ⟨-,hH,-,-⟩ := contrast_mixture_bounds a c κ δ v ha (by linarith) (by linarith) hκ hκ'
    (by nlinarith)
  change ∀ t, contrastWeight a c v t/2 ≤ mixture a c κ v t ∧ 0 ≤ mixture a c κ v t ∧
    mixture a c κ v t ≤ 2 at hH
  have hHc : Continuous (mixture a c κ v) := by unfold mixture contrastWeight; fun_prop
  have hnc : Continuous (nearCut θ x) := by unfold nearCut; fun_prop
  have hn (y : ℝ) : 0 ≤ nearCut θ x y ∧ nearCut θ x y ≤ 1 := hθ _
  have hHb (y : ℝ) : |mixture a c κ v (x-y)| ≤ 2 := by
    rw [abs_of_nonneg (hH _).2.1]; exact (hH _).2.2
  have tail := scale_tail (f := fun y => 1-nearCut θ x y) (σ := partnerScale a v) (a := a) (x := x)
    (fun y => ⟨by linarith [(hn y).2],by linarith [(hn y).1]⟩) hL.le
    ((mul_le_mul_of_nonneg_left hσv hL.le).trans hσ) (fun y hy => by
      have := mean_shift_le ha ha' hy
      unfold nearCut
      rw [h1,sub_self]
      rw [abs_mul,abs_div,abs_abs]
      norm_num
      rw [← mul_div_assoc,div_le_iff₀ hx₀]; linarith)
  have hlow : partnerMean (partnerScale a v) a x (fun y => mixture a c κ v (x-y)) -
      2*partnerMean (partnerScale a v) a x (fun y => 1-nearCut θ x y) ≤
      partnerMean (partnerScale a v) a x (fun y => nearCut θ x y*mixture a c κ v (x-y)) := by
    rw [← partner_const_mul,← partner_sub (M := 2) (N := 2) (by fun_prop) (by fun_prop) hHb
      (fun y => by rw [abs_of_nonneg (by linarith [(hn y).2])]; linarith [(hn y).1])]
    refine partner_mono (M := 4) (N := 2) (by fun_prop) (by fun_prop) (fun y => ?_) (fun y => ?_)
      fun y => ?_
    · have := hHb y; have := hn y
      rw [abs_le] at *; constructor <;> linarith
    · rw [abs_mul,abs_of_nonneg (hn y).1]
      calc _ ≤ 1*2 := mul_le_mul (hn y).2 (hHb y) (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    · nlinarith [mul_le_mul_of_nonneg_left (hH (x-y)).2.2 (by linarith [(hn y).2] : 0 ≤ 1-nearCut θ x y),
        show mixture a c κ v (x-y) = contrastWeight a c v (x-y)-κ*contrastWeight a (4*c) v (x-y) from rfl]
  have hmix : partnerMean (partnerScale a v) a x (fun y => mixture a c κ v (x-y)) =
      normalizedTilt c v x-κ*normalizedTilt (4*c) v x := by
    have hb (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 24) (y : ℝ) : |contrastWeight a d v (x-y)| ≤ 2 := by
      obtain ⟨p,q⟩ := contrast_amplitude ha ha' hd (v := v) (by nlinarith)
      obtain ⟨p',-⟩ := pairDenominator_bounds ha ha' hd (v := v) (by nlinarith)
      change |Real.sqrt _*Real.exp _| ≤ 2
      rw [abs_mul,abs_of_nonneg p,abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-(d*(x-y)^2)/(2*pairDenominator a d v)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
          (by linarith))
      calc _ ≤ 2*1 := mul_le_mul q this (Real.exp_pos _).le (by norm_num)
        _ = 2 := by norm_num
    have hcc (d : ℝ) : Continuous fun y => contrastWeight a d v (x-y) := by
      unfold contrastWeight; fun_prop
    unfold mixture
    rw [partner_sub (M := 2) (N := κ*2) (hcc _) ((hcc _).const_mul _) (hb c (by linarith) (by linarith))
      (fun y => by rw [abs_mul,abs_of_nonneg hκ]; gcongr; exact hb (4*c) (by linarith) (by linarith) y),
      partner_const_mul,partner_contrast ha ha' (by linarith),partner_contrast ha ha' (by linarith)]
    · linarith [(pairDenominator_bounds ha ha' (d := 4*c) (v := v) (by linarith) (by nlinarith)).1]
    · linarith [(pairDenominator_bounds ha ha' (d := c) (v := v) (by linarith) (by nlinarith)).1]
  rw [hmix] at hlow
  set φ := gauss c x with hφ
  have hφ₀ : 0 < φ := gauss_pos c x
  set S := Real.sqrt (1+c*(v:ℝ))
  have hS : 1 ≤ S := Real.one_le_sqrt.mpr (by nlinarith)
  have e₁ : normalizedTilt c v x = S*φ := rfl
  have e₂ : normalizedTilt (4*c) v x ≤ 2*(φ*Real.exp (-(3*c*x^2/2))) := by
    have h₁ : normalizedTilt (4*c) v x = Real.sqrt (1+4*c*(v:ℝ))*(φ*Real.exp (-(3*c*x^2/2))) := by
      unfold normalizedTilt
      rw [hφ,gauss,← Real.exp_add]; ring_nf
    rw [h₁]
    gcongr
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  set E := Real.exp (-(3*c*x^2/2))
  set T := Real.exp (-(tailRate δ*x^2/16))
  have hρ : 0 < rowMargin x := by unfold rowMargin; positivity
  have hρ₁ : rowMargin x ≤ 1 := by
    unfold rowMargin
    have : Real.exp (-(22*(1+|x|))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hT : 8*T ≤ rowMargin x*φ/2 := by
    have h₁ : T ≤ Real.exp (-4)*(Real.exp (-(22*(1+|x|)))*φ) := by
      rw [hφ,gauss,← Real.exp_add,← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := hL₁ x hx
      nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg x)]
    have h₂ : 8*Real.exp (-4) ≤ 7/32 := by
      have h₃ : (2.7:ℝ)^4 ≤ Real.exp 4 := by
        have : Real.exp 4 = Real.exp 1^4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; gcongr; linarith [Real.exp_one_gt_d9]
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      norm_num at h₃ ⊢; linarith
    have h₄ : 0 < Real.exp (-(22*(1+|x|)))*φ := by positivity
    unfold rowMargin
    nlinarith [mul_le_mul_of_nonneg_right h₂ h₄.le]
  have hk : 4*(κ*(φ*E)) ≤ rowMargin x*φ/2 := by
    have := mul_le_mul_of_nonneg_left (hchoice c hc x) hφ₀.le
    unfold rowMargin; linarith
  have hE : 0 ≤ κ*(φ*E) := by positivity
  have hT₀ : 0 < T := Real.exp_pos _
  rw [e₁] at hlow ⊢
  have h₅ : S*φ-2*(κ*(φ*E))-4*T ≤ partnerMean (partnerScale a v) a x
      (fun y => nearCut θ x y*mixture a c κ v (x-y)) := by
    have := mul_le_mul_of_nonneg_left e₂ hκ
    linarith
  calc S*φ ≤ (1+rowMargin x)*(S*φ-2*(κ*(φ*E))-4*T) := by
        have h₆ : rowMargin x*φ ≤ rowMargin x*(S*φ) := by
          gcongr; exact le_mul_of_one_le_left hφ₀.le hS
        have h₇ : rowMargin x*(2*(κ*(φ*E))+4*T) ≤ 1*(2*(κ*(φ*E))+4*T) := by gcongr
        nlinarith
    _ ≤ _ := by gcongr

end WindowMean
