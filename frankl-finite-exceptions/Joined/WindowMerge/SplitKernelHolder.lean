module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Interval

namespace WindowMerge

noncomputable section

theorem integrable_complementary_powers {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s+t = 1)
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hg₀ : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => (f x)^s*(g x)^t) μ ∧
      (∫ x, (f x)^s*(g x)^t ∂μ) ≤ (∫ x, f x ∂μ)^s * (∫ x, g x ∂μ)^t := by
  let p := 1/s
  let q := 1/t
  have hp : 0 < p := div_pos zero_lt_one hs
  have hq : 0 < q := div_pos zero_lt_one ht
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_,?_⟩
    · dsimp only [p]
      exact (lt_div_iff₀ hs).2 (by linarith)
    · dsimp only [p,q]
      field_simp
      linarith
  have hfp : ∀ᵐ x ∂μ, ((f x)^s)^p = f x := by
    filter_upwards [hf₀] with x hx
    rw [← Real.rpow_mul hx,show s*p = 1 by dsimp only [p]; field_simp,Real.rpow_one]
  have hgq : ∀ᵐ x ∂μ, ((g x)^t)^q = g x := by
    filter_upwards [hg₀] with x hx
    rw [← Real.rpow_mul hx,show t*q = 1 by dsimp only [q]; field_simp,Real.rpow_one]
  have hfm : MemLp (fun x => f x^s) (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff
      (hf.aestronglyMeasurable.aemeasurable.pow_const s).aestronglyMeasurable
      (by simp [hp]) (by simp)).1
    rw [ENNReal.toReal_ofReal hp.le]
    refine hf.congr ?_
    filter_upwards [hf₀,hfp] with x hx hxeq
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _),hxeq]
  have hgm : MemLp (fun x => g x^t) (ENNReal.ofReal q) μ := by
    apply (integrable_norm_rpow_iff
      (hg.aestronglyMeasurable.aemeasurable.pow_const t).aestronglyMeasurable
      (by simp [hq]) (by simp)).1
    rw [ENNReal.toReal_ofReal hq.le]
    refine hg.congr ?_
    filter_upwards [hg₀,hgq] with x hx hxeq
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _),hxeq]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (hf₀.mono fun x hx => Real.rpow_nonneg hx s) (hg₀.mono fun x hx => Real.rpow_nonneg hx t) hfm hgm
  rw [integral_congr_ae hfp,integral_congr_ae hgq,
    show 1/p=s by dsimp only [p]; field_simp,show 1/q=t by dsimp only [q]; field_simp] at h
  haveI := hpq.ennrealOfReal
  exact ⟨hfm.integrable_mul hgm,h⟩

theorem integral_complementary_powers {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s+t = 1)
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hg₀ : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x)^s*(g x)^t ∂μ) ≤ (∫ x, f x ∂μ)^s * (∫ x, g x ∂μ)^t :=
  (integrable_complementary_powers μ f g s t hs ht hst hf₀ hg₀ hf hg).2

private theorem left_triangle_section (p a x : ℝ) (hx : 0 < x) :
    let m := volume.restrict (Ioi (0:ℝ))
    let H := (Iic x).indicator (fun y : ℝ => a*|x|^(p-5/4)*|y|^(-3/4:ℝ))
    Integrable H m ∧ (∫ y, H y ∂m) = 4*(a*x^(p-1)) := by
  dsimp only
  let V := (fun y : ℝ => |y|^(-3/4:ℝ))
  have he : (volume.restrict (Ioi (0:ℝ))).restrict (Iic x) = volume.restrict (Ioc 0 x) := by
    rw [Measure.restrict_restrict measurableSet_Iic]
    congr 1
    ext y
    simp [and_comm]
  have heq : EqOn V (fun y : ℝ => y^(-3/4:ℝ)) (Ioc 0 x) :=
    fun y hy => by simp [V,abs_of_pos hy.1]
  have hi : IntervalIntegrable (fun y : ℝ => y^(-3/4:ℝ)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  constructor
  · rw [integrable_indicator_iff measurableSet_Iic,IntegrableOn,he]
    have hV : Integrable V (volume.restrict (Ioc 0 x)) :=
      hi.1.congr (heq.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioc)).symm
    exact hV.const_mul _
  · rw [integral_indicator measurableSet_Iic,he,abs_of_pos hx,integral_const_mul,
      setIntegral_congr_fun measurableSet_Ioc heq,← intervalIntegral.integral_of_le hx.le,
      integral_rpow (Or.inl (by norm_num : -1 < (-3/4:ℝ)))]
    have he₀ : (-3/4:ℝ)+1 = 1/4 := by norm_num
    rw [he₀,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),sub_zero]
    calc
      _ = (4*a)*(x^(p-5/4)*x^(1/4:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hx,show p-5/4+1/4 = p-1 by ring]; ring

private theorem right_triangle_section (p b y : ℝ) (hp : p ≤ 3) (hy : 0 < y) :
    let m := volume.restrict (Ioi (0:ℝ))
    let H := (Ici y).indicator (fun x : ℝ => b*|y|^(9/4:ℝ)*|x|^(p-17/4))
    Integrable H m ∧ (∫ x, H x ∂m) = (1/(13/4-p))*(b*y^(p-1)) := by
  dsimp only
  let V := (fun x : ℝ => |x|^(p-17/4))
  have he : (volume.restrict (Ioi (0:ℝ))).restrict (Ici y) = volume.restrict (Ici y) := by
    rw [Measure.restrict_restrict measurableSet_Ici,inter_eq_left.mpr (Ici_subset_Ioi.2 hy)]
  have heq : EqOn V (fun x : ℝ => x^(p-17/4)) (Ici y) :=
    fun x hx => by simp [V,abs_of_pos (hy.trans_le hx)]
  have hp' : p-17/4 < -1 := by linarith
  have hi : IntegrableOn (fun x : ℝ => x^(p-17/4)) (Ici y) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_Ioi_rpow_of_lt hp' hy)
  constructor
  · rw [integrable_indicator_iff measurableSet_Ici,IntegrableOn,he]
    have hV : Integrable V (volume.restrict (Ici y)) :=
      hi.congr (heq.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ici)).symm
    exact hV.const_mul _
  · rw [integral_indicator measurableSet_Ici,he,abs_of_pos hy,integral_const_mul,
      setIntegral_congr_fun measurableSet_Ici heq,integral_Ici_eq_integral_Ioi,integral_Ioi_rpow_of_lt hp' hy]
    have he₀ : p-17/4+1 = p-13/4 := by ring
    rw [he₀]
    calc
      _ = (1/(13/4-p))*b*(y^(9/4:ℝ)*y^(p-13/4)) := by
        rw [show p-13/4 = -(13/4-p) by ring,div_neg]
        ring
      _ = _ := by rw [← Real.rpow_add hy,show (9/4:ℝ)+(p-13/4)=p-1 by ring]; ring

/-- The weighted Hölder bound used for the covariance term on the
triangle where the first distance dominates the second. -/
theorem split_covariance_triangle_integrable (p : ℝ) (hp : p ≤ 3)
    (A B : ℝ → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hA₀ : ∀ x, 0 ≤ A x) (hB₀ : ∀ y, 0 ≤ B y)
    (hiA : IntegrableOn (fun x => x^(p-1)*A x) (Ioi (0:ℝ)))
    (hiB : IntegrableOn (fun y => y^(p-1)*B y) (Ioi (0:ℝ))) :
    let m := volume.restrict (Ioi (0:ℝ))
    let T (z : ℝ × ℝ) := if z.2 ≤ z.1 then
      |z.1|^(p-2)*(A z.1)^(3/4:ℝ)*(B z.2)^(1/4:ℝ) else 0
    Integrable T (m.prod m) ∧ (∫ z, T z ∂m.prod m) ≤
      (4*(∫ x in Ioi (0:ℝ), x^(p-1)*A x))^(3/4:ℝ) *
        ((1/(13/4-p))*(∫ y in Ioi (0:ℝ), y^(p-1)*B y))^(1/4:ℝ) := by
  let m := volume.restrict (Ioi (0:ℝ))
  let tri := {z : ℝ × ℝ | z.2 ≤ z.1}
  let F := tri.indicator (fun z : ℝ × ℝ => A z.1*|z.1|^(p-5/4)*|z.2|^(-3/4:ℝ))
  let G := tri.indicator (fun z : ℝ × ℝ => B z.2*|z.2|^(9/4:ℝ)*|z.1|^(p-17/4))
  have hmtri : MeasurableSet tri := measurableSet_le measurable_snd measurable_fst
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hF₀ (z : ℝ × ℝ) : 0 ≤ F z := by
    unfold F
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg (hA₀ _) (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _)) z
  have hG₀ (z : ℝ × ℝ) : 0 ≤ G z := by
    unfold G
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg (hB₀ _) (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _)) z
  have hleft : ∀ᵐ x ∂m, Integrable (fun y => F (x,y)) m ∧
      (∫ y, F (x,y) ∂m) = 4*(x^(p-1)*A x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h := left_triangle_section p (A x) x hx
    have heq : (fun y => F (x,y)) = (Iic x).indicator (fun y => A x*|x|^(p-5/4)*|y|^(-3/4:ℝ)) := rfl
    rw [heq]
    exact ⟨h.1, by simpa only [mul_comm (A x) (x^(p-1))] using h.2⟩
  have hright : ∀ᵐ y ∂m, Integrable (fun x => G (x,y)) m ∧
      (∫ x, G (x,y) ∂m) = (1/(13/4-p))*(y^(p-1)*B y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h := right_triangle_section p (B y) y hp hy
    have heq : (fun x => G (x,y)) = (Ici y).indicator (fun x => B y*|y|^(9/4:ℝ)*|x|^(p-17/4)) := rfl
    rw [heq]
    exact ⟨h.1, by simpa only [mul_comm (B y) (y^(p-1))] using h.2⟩
  have hiF : Integrable F (m.prod m) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨hleft.mono (fun _ h => h.1),?_⟩
    simp only [Real.norm_of_nonneg (hF₀ _)]
    exact (hiA.const_mul 4).congr (hleft.mono fun _ h => h.2.symm)
  have hiG : Integrable G (m.prod m) := by
    refine (integrable_prod_iff' hG.aestronglyMeasurable).2 ⟨hright.mono (fun _ h => h.1),?_⟩
    simp only [Real.norm_of_nonneg (hG₀ _)]
    exact (hiB.const_mul (1/(13/4-p))).congr (hright.mono fun _ h => h.2.symm)
  obtain ⟨hi,h⟩ := integrable_complementary_powers (m.prod m) F G (3/4) (1/4) (by norm_num)
    (by norm_num) (by norm_num) (Filter.Eventually.of_forall hF₀) (Filter.Eventually.of_forall hG₀) hiF hiG
  rw [integral_prod F hiF,integral_prod_symm G hiG,
    integral_congr_ae (hleft.mono fun _ h => h.2),integral_congr_ae (hright.mono fun _ h => h.2),
    integral_const_mul,integral_const_mul] at h
  dsimp only
  have hx : ∀ᵐ z : ℝ × ℝ ∂m.prod m, 0 < z.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).2
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => Filter.Eventually.of_forall fun _ => hx)
  have hy : ∀ᵐ z : ℝ × ℝ ∂m.prod m, 0 < z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
      (Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
  have he : (fun z : ℝ × ℝ => if z.2 ≤ z.1 then
      |z.1|^(p-2)*(A z.1)^(3/4:ℝ)*(B z.2)^(1/4:ℝ) else 0) =ᵐ[m.prod m]
      fun z => (F z)^(3/4:ℝ)*(G z)^(1/4:ℝ) := by
    filter_upwards [hx,hy] with z hx hy
    by_cases ht : z.2 ≤ z.1
    · simp only [F,G,tri,indicator_of_mem (show z ∈ tri from ht),ite_eq_left ht]
      rw [Real.mul_rpow (mul_nonneg (hA₀ _) (Real.rpow_nonneg (abs_nonneg _) _))
        (Real.rpow_nonneg (abs_nonneg _) _), Real.mul_rpow (hA₀ _) (Real.rpow_nonneg (abs_nonneg _) _),
        Real.mul_rpow (mul_nonneg (hB₀ _) (Real.rpow_nonneg (abs_nonneg _) _))
          (Real.rpow_nonneg (abs_nonneg _) _), Real.mul_rpow (hB₀ _) (Real.rpow_nonneg (abs_nonneg _) _)]
      simp only [← Real.rpow_mul (abs_nonneg _)]
      have hX : |z.1|^((p-5/4)*(3/4)) * |z.1|^((p-17/4)*(1/4)) = |z.1|^(p-2) := by
        rw [← Real.rpow_add (abs_pos.mpr hx.ne')]
        congr 1
        ring
      have hY : |z.2|^((-3/4:ℝ)*(3/4)) * |z.2|^((9/4:ℝ)*(1/4)) = 1 := by
        rw [← Real.rpow_add (abs_pos.mpr hy.ne'),show (-3/4:ℝ)*(3/4)+(9/4)*(1/4)=0 by norm_num,
          Real.rpow_zero]
      symm
      calc
        _ = (|z.1|^((p-5/4)*(3/4))*|z.1|^((p-17/4)*(1/4))) *
            (|z.2|^((-3/4:ℝ)*(3/4))*|z.2|^((9/4:ℝ)*(1/4))) *
            (A z.1)^(3/4:ℝ)*(B z.2)^(1/4:ℝ) := by ring
        _ = _ := by rw [hX,hY,mul_one]
    · simp [F,G,tri,ht,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)]
  exact ⟨hi.congr he.symm,(le_of_eq (integral_congr_ae he)).trans h⟩

end
end WindowMerge
