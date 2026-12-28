module

public import Joined.WindowMerge.MeasuredCappedRecursion
public import Joined.WindowMerge.MeasuredSplitMean
public import Joined.WindowMerge.SplitRectangle

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

theorem child_power_clip {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X) (R h : ℝ)
    (hR : 0 < R) (hh : 2 < h) (hb : ∀ x, |X x| ≤ R) :
    Integrable (fun x => |X x|^h) μ ∧ (∫ x, |X x|^h ∂μ)^(1/h) ≤ R := by
  have hp : 0 < h := by linarith
  have hle x := Real.rpow_le_rpow (abs_nonneg _) (hb x) hp.le
  have hi : Integrable (fun x => |X x|^h) μ := by
    refine (integrable_const (R^h)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hle x
  refine ⟨hi, ?_⟩
  have ht : (∫ x, |X x|^h ∂μ) ≤ R^h := by
    simpa using integral_mono hi (integrable_const (R^h)) hle
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ht
    (by positivity : 0 ≤ 1/h)).trans_eq ?_
  rw [← Real.rpow_mul hR.le, one_div, mul_inv_cancel₀ hp.ne', Real.rpow_one]

private theorem spread_le_unit {W : Type*} [MeasurableSpace W] (w : Measure W) [IsProbabilityMeasure w]
            (Z : W → ℝ) (z : ℝ) : measuredCutoffSpread w Z z ≤ 1 := by
          have ht : measuredCutoffTail w Z z ∈ Icc (0:ℝ) 1 :=
            ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])⟩
          exact Real.sqrt_le_one.mpr ((mul_le_of_le_one_right ht.1 (sub_le_self _ ht.1)).trans ht.2)

/-- A measured local merge. X and Y have already been centered and a
is the sum of the original child means. The split comparison is needed
only for the linear test and the two indicated powers. -/
theorem measured_split_cap_from_kernels {Ω Ω' Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (R a p ρ k e : ℝ) (hR : 0 < R) (hρ : 0 ≤ ρ) (hk : 0 ≤ k) (he₀ : 0 ≤ e)
    (hB : ∀ x, |X x| ≤ R) (hC : ∀ x, |Y x| ≤ R)
    (Q K : ℝ × ℝ → ℝ) (hQ : Measurable Q) (hK : Measurable K)
    (hcX : (∫ x, X x ∂ν₁) = 0) (hcY : (∫ y, Y y ∂ν₂) = 0)
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J : Ω → ℝ) (S : Ω' → ℝ) (lo hi h : ℝ) (hlohi : lo ≤ hi) (hh : 2 < h) (hh₃ : h ≤ 3) (hp : h < p)
    (hJm : Measurable J) (hSm : Measurable S) (hJi : Integrable J μ)
    (hJ : ∀ᵐ x ∂μ, J x ∈ Icc lo hi) (hS : ∀ᵐ y ∂ν, S y ∈ Icc lo hi)
    (gain err : ℝ → ℝ) (hg : IntervalIntegrable gain volume lo hi)
    (he : IntervalIntegrable err volume lo hi)
    (hgain : ∀ z ∈ Icc lo hi, 0 ≤ gain z) (herr : ∀ z ∈ Icc lo hi, 0 ≤ err z)
    (hdiff : ∀ z ∈ Icc lo hi, 0 ≤ measuredCutoffTail ν S z+(gain z-err z) ∧
      measuredCutoffTail ν S z+(gain z-err z) ≤ measuredCutoffTail μ J z) :
    let m := ∫ y, S y ∂ν
    let δ := ∫ z in lo..hi, gain z-err z
    let A₁ := ∫ x, |X x|^h ∂ν₁
    let A₂ := ∫ y, |Y y|^h ∂ν₂
    let H := A₁^(2/h)+A₂^(2/h)
    let V := (∫ x, (X x)^2 ∂ν₁)+(∫ y, (Y y)^2 ∂ν₂)
    let D := ∫ z in lo..hi, h*|z-m|^(h-1)*(gain z+err z)
    let A x := measuredCutoffTail ν₁ X x*(1-measuredCutoffTail ν₁ X x)
    let B y := measuredCutoffTail ν₂ Y y*(1-measuredCutoffTail ν₂ Y y)
    let coeff (u : ℝ) := 16*(u-1)*Real.sqrt (2*ρ)+8*k*(R/(u^(1/p)*(1-(u-1)/(p-1))^(1-1/p)))
    let loss (u : ℝ) := 4*u*(u-1)*(2*R)^(u-2)*e*R^2+e
    let α := max (coeff 2) (coeff h)
    let L := max (loss 2) (loss h)
    let η := k*(2+4/(h-2))^2*R
    lo ≤ m+δ →
    (∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      |Q (x,y)| ≤ ρ*Real.sqrt (A x)*Real.sqrt (B y)+e ∧
      |Q (x,y)| ≤ 2*A x ∧ |Q (x,y)| ≤ 2*B y ∧
      |K (x,y)| ≤ k*(A x)^(1-1/p)*(B y)^(1/p) ∧
      |K (x,y)| ≤ k*(A x)^(1/p)*(B y)^(1-1/p) ∧
      |K (x,y)| ≤ k*Real.sqrt (A x)*Real.sqrt (B y)) →
    |m-a-(∫ x in (-R)..R, ∫ y in (-R)..R, K (x,y))| ≤ e →
    (∀ u : ℝ, u = 2 ∨ u = h →
      |(∫ z, |S z-a|^u ∂ν)-(∫ w, |X w.1+Y w.2|^u ∂ν₁.prod ν₂)-
        ((∫ x in (-R)..R, ∫ y in (-R)..R, u*(u-1)*|x+y|^(u-2)*Q (x,y))+
         (∫ x in (-R)..R, ∫ y in (-R)..R, u*(x+y)*|x+y|^(u-2)*K (x,y)))| ≤ e) →
    ∃ c ∈ Icc lo hi, (∫ x, min (J x) c ∂μ) = m+δ ∧
      (∫ x, (min (J x) c-(m+δ))^2 ∂μ) ≤
        (1+α)*V+L+(∫ z in lo..hi, 2*|z-m| *(gain z+err z)) ∧
      (∫ x, |min (J x) c-(m+δ)|^h ∂μ)^(2/h) ≤
        9/8*((1+e)*((1+η)*(1+α+η)*H+(1+η)*24^(2/h)*V+(1+η)*L^(2/h))
          +e+e^2+|D|^(2/h))+9*δ^2 := by
  intro m δ A₁ A₂ H V D A B coeff loss α L η hlow hbound hlin hpow
  have hrr : -R ≤ R := by linarith
  have hclipX : ∀ᵐ x ∂ν₁, X x ∈ Icc (-R) R := Filter.Eventually.of_forall fun x => abs_le.mp (hB x)
  have hclipY : ∀ᵐ y ∂ν₂, Y y ∈ Icc (-R) R := Filter.Eventually.of_forall fun y => abs_le.mp (hC y)
  have hα : 0 ≤ α := by
    have hr : 0 ≤ 1-((2:ℝ)-1)/(p-1) :=
      sub_nonneg.mpr ((div_le_one (by linarith : 0 < p-1)).2 (by linarith))
    apply le_trans _ (le_max_left _ _)
    unfold coeff
    positivity
  have hL : 0 ≤ L := by
    apply le_trans _ (le_max_left _ _)
    unfold loss
    positivity
  have hη : 0 ≤ η := by unfold η; positivity
  have hraw (u : ℝ) (hu : u = 2 ∨ u = h) :
      (∫ z, |S z-a|^u ∂ν) ≤ (∫ w, |X w.1+Y w.2|^u ∂ν₁.prod ν₂)+
        α*((∫ x, |X x|^u ∂ν₁)+(∫ y, |Y y|^u ∂ν₂))+L := by
    have hu₂ : 2 ≤ u := by rcases hu with rfl|rfl <;> linarith
    have hu₃ : u ≤ 3 := by rcases hu with rfl|rfl <;> linarith
    have hup : u < p := by rcases hu with rfl|rfl <;> linarith
    have ha : coeff u ≤ α := by rcases hu with rfl|rfl; exact le_max_left _ _; exact le_max_right _ _
    have hl : loss u ≤ L := by rcases hu with rfl|rfl; exact le_max_left _ _; exact le_max_right _ _
    have hr := measured_raw_split_error ν₁ ν₂ X Y hX hY Q K 0 0 R u p ρ e k
      hR hu₂ hu₃ hup hρ he₀ hk (by simpa using hclipX) (by simpa using hclipY) hQ hK
      (by
        intro x hx y hy
        obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hbound x (by simpa using hx) y (by simpa using hy)
        exact ⟨h₁,h₂,h₃,h₄,h₅⟩)
    simp only [zero_sub, zero_add, sub_zero] at hr
    have hm := mul_le_mul_of_nonneg_right ha
      (show 0 ≤ (∫ x, |X x|^u ∂ν₁)+(∫ y, |Y y|^u ∂ν₂) from
        add_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
          (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _))
    unfold coeff at hm
    unfold loss at hl
    linarith only [(abs_le.mp hr).2, (abs_le.mp (hpow u hu)).2, hm, hl]
  refine measured_capped_split_bounds ν₁ ν₂ X Y hX hY R R a α η L e hα hη hL he₀ hB hC
    hcX hcY μ ν J S lo hi h hlohi hh.le hh₃ hJm hSm hJi hJ hS gain err hg he hgain herr
    hdiff hlow ?_ ?_ (hraw h (Or.inr rfl))
  · obtain ⟨hiX,hx⟩ := child_power_clip ν₁ X hX R h hR hh hB
    obtain ⟨hiY,hy⟩ := child_power_clip ν₂ Y hY R h hR hh hC
    let F (x y : ℝ) := if x ∈ Icc (-R) R then K (x,y) else 0
    let n := volume.restrict (Ioc (-R) R)
    have hkb (x y : ℝ) (hy' : y ∈ Ioc (-R) R) : |F x y| ≤ k := by
      unfold F
      split_ifs with hx'
      · exact (hbound x hx' y ⟨hy'.1.le,hy'.2⟩).2.2.2.2.2.trans
          ((mul_le_of_le_one_right (mul_nonneg hk (Real.sqrt_nonneg (A x))) (spread_le_unit ν₂ Y y)).trans
            (mul_le_of_le_one_right hk (spread_le_unit ν₁ X x)))
      · simpa using hk
    have hf : Measurable (Function.uncurry F) := by
      exact hK.ite (measurableSet_Icc.preimage measurable_fst) measurable_const
    have hi : Integrable (Function.uncurry F) (n.prod n) := by
      refine (integrable_const k).mono' hf.aestronglyMeasurable ?_
      unfold n
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
      simpa only [Real.norm_eq_abs, Function.uncurry] using hkb z.1 z.2 hz.2
    have hfi x : IntervalIntegrable (F x) volume (-R) R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrr]
      refine (integrable_const k).mono' (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy'
      simpa only [Real.norm_eq_abs] using hkb x y hy'
    have hfo : IntervalIntegrable (fun x => ∫ y in (-R)..R, F x y) volume (-R) R := by
      simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le hrr,intervalIntegral.integral_of_le hrr]
      exact hi.integral_prod_left
    have hid : |m-a-(∫ x in (-R)..R, ∫ y in (-R)..R, F x y)| ≤ e := by
      rw [intervalIntegral.integral_congr (g := fun x => ∫ y in (-R)..R, K (x,y)) (by
        intro x hx'
        rw [uIcc_of_le hrr] at hx'
        simp only [F, ite_eq_left hx'])]
      exact hlin
    have hmean := measured_split_mean_exact_norms ν₁ ν₂ X Y hX hY (-R) R (-R) R 0 0 h k e
      (m-a) hrr hrr hk hh hclipX hclipY (by simpa using hiX) (by simpa using hiY) F hfi hfo
      (by
        intro x hx' y hy'
        rw [show F x y = K (x,y) by simp only [F, ite_eq_left hx'] ]
        exact (hbound x hx' y hy').2.2.2.2.2) hid
    simp only [sub_zero] at hmean
    have hA : 0 ≤ A₁ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    have hB' : 0 ≤ A₂ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    have hsy : A₂^(1/h) ≤ Real.sqrt H := by
      apply Real.le_sqrt_of_sq_le
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB', show 1/h*(2:ℕ)=2/h by push_cast; ring]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hA _)
    have hη' : k*(2+4/(h-2))^2*A₁^(1/h) ≤ η :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    exact hmean.trans (add_le_add (mul_le_mul hη' hsy (Real.rpow_nonneg hB' _) hη) le_rfl)
  · simpa only [Real.rpow_two, sq_abs] using hraw 2 (Or.inl rfl)

end
end WindowMerge
