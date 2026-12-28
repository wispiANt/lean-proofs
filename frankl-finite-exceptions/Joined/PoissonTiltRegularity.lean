module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Joined.PoissonStepFive
public import Joined.PoissonWeightEstimates

@[expose] public section

/-! Boundary and integrability conditions in the weighted comparison. -/

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace Diffuse

set_option maxHeartbeats 650000 in
/-- A regular nonnegative nondecreasing exponent has the weighted
integration conditions, using only quadratic behaviour near zero. -/
theorem poisson_tilt_conditions_of_bounds (sign d : ℝ) (hdecay : 0 < d ∧ d < 1)
    (H H' : ℝ → ℝ) (hder : ∀ y, HasDerivAt H (H' y) y) (hcont : Continuous H')
    (hn : ∀ y ≥ 0, 0 ≤ H y) (hm : ∀ y ≥ 0, 0 ≤ H' y)
    (B : ℝ) (hB : 0 ≤ B)
    (hB₁ : ∀ y ∈ Ioc (0 : ℝ) 1, H y ≤ B*y^2)
    (hB₂ : ∀ y ∈ Ioc (0 : ℝ) 1, H' y ≤ B*y) :
    TiltIntegralConditions sign d (fun y => 1-Real.exp (-H y))
      (fun y => Real.exp (-H y)*H' y) := by
  let a := if sign = 1 then d else 1-d
  let K (y : ℝ) := 1-Real.exp (-H y)
  let K' (y : ℝ) := Real.exp (-H y)*H' y
  let W := positiveTiltWeight a
  let W' := positiveTiltWeightDeriv a
  change TiltIntegralConditions sign d K K'
  have ha : 0 < a := by dsimp [a]; split <;> linarith [hdecay.1,hdecay.2]
  have hK (y : ℝ) : HasDerivAt K (K' y) y := by
    convert ((hder y).neg.exp).const_sub 1 using 1
    dsimp [K',Pi.neg_apply]
    ring
  have hKval (y : ℝ) (hy : 0 ≤ y) : 0 ≤ K y ∧ K y ≤ 1 ∧ K y ≤ H y := by
    have h₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn y hy))
    have h₂ := Real.add_one_le_exp (-H y)
    exact ⟨sub_nonneg.mpr h₁,by dsimp [K]; linarith [Real.exp_nonneg (-H y)],by dsimp [K]; linarith⟩
  have hK'val (y : ℝ) (hy : 0 ≤ y) : 0 ≤ K' y ∧ K' y ≤ H' y := by
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn y hy))
    exact ⟨mul_nonneg (Real.exp_nonneg _) (hm y hy),mul_le_of_le_one_left (hm y hy) he⟩
  have hmK : MonotoneOn K (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun y _ => (hK y).continuousAt.continuousWithinAt)
    (fun y _ => (hK y).differentiableAt.differentiableWithinAt) (fun y hy => by
      rw [(hK y).deriv]
      exact (hK'val y (interior_subset hy)).1)
  have hmon : Monotone (fun y : ℝ => K (max y 0)) :=
    fun x y hxy => hmK (show max x 0 ∈ Ici (0:ℝ) from (le_max_right x (0:ℝ)))
      (show max y 0 ∈ Ici (0:ℝ) from (le_max_right y (0:ℝ))) (max_le_max_right _ hxy)
  obtain ⟨L,hL⟩ : ∃ L, Tendsto K atTop (𝓝 L) := by
    let F := fun y : ℝ => K (max y 0)
    have hbK : BddAbove (range F) := ⟨1,by rintro _ ⟨y,rfl⟩; exact (hKval _ (le_max_right _ _)).2.1⟩
    refine ⟨⨆ y, F y,(tendsto_atTop_ciSup hmon hbK).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    simp [F,max_eq_left hy]
  have hiK' : IntegrableOn K' (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun y _ => hK y) (fun y hy => (hK'val y hy.le).1) hL
  have hmeasW : Measurable W := by unfold W positiveTiltWeight; fun_prop
  have hmeasW' : Measurable W' := by unfold W' positiveTiltWeightDeriv; fun_prop
  have hmeasK : Measurable K :=
    (continuous_iff_continuousAt.mpr (fun y => (hK y).continuousAt)).measurable
  have hmeasK' : Measurable K' := by
    exact Real.continuous_exp.measurable.comp (measurable_neg.comp
      (continuous_iff_continuousAt.mpr (fun y => (hder y).continuousAt)).measurable) |>.mul hcont.measurable
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hnear (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) :
      ‖W y*K' y‖ ≤ 2*B ∧ ‖W' y*K y‖ ≤ 4*(a+1)*B ∧ 0 ≤ W y*K y ∧ W y*K y ≤ 2*B*y := by
    have ⟨hw₀,hw₁,hw₂⟩ := poisson_positive_weight_near_zero a y ha hy.1 hy.2
    have ⟨hk₀,_,hk₁⟩ := hKval y hy.1.le
    have ⟨hk'₀,hk'₁⟩ := hK'val y hy.1.le
    change 0 ≤ W y at hw₀
    change W y ≤ 2/y at hw₁
    change |W' y| ≤ 4*(a+1)/y^2 at hw₂
    have hy₀ : 0 < y := hy.1
    have h₁ := mul_le_mul hw₁ (hk'₁.trans (hB₂ y hy)) hk'₀ (by positivity : 0 ≤ 2/y)
    have h₂ := mul_le_mul hw₂ (hk₁.trans (hB₁ y hy)) hk₀ (by positivity : 0 ≤ 4*(a+1)/y^2)
    have h₃ := mul_le_mul hw₁ (hk₁.trans (hB₁ y hy)) hk₀ (by positivity : 0 ≤ 2/y)
    rw [Real.norm_of_nonneg (mul_nonneg hw₀ hk'₀),Real.norm_eq_abs,abs_mul,abs_of_nonneg hk₀]
    exact ⟨h₁.trans_eq (by field_simp [hy.1.ne']),h₂.trans_eq (by field_simp [hy.1.ne']),
      mul_nonneg hw₀ hk₀,h₃.trans_eq (by field_simp [hy.1.ne'])⟩
  have hi₁ : IntegrableOn (fun y => W y*K' y) (Ioi 0) := by
    rw [hsplit,integrableOn_union]
    refine ⟨(integrableOn_const measure_Ioc_lt_top.ne).mono' (hmeasW.mul hmeasK').aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioc |>.mono fun y hy => (hnear y hy).1),?_⟩
    refine ((hiK'.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul 2).mono'
      (hmeasW.mul hmeasK').aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with y hy
    have ⟨hw₀,hw₁,_⟩ := poisson_positive_weight_far a y ha hy.le
    have hy₀ : 0 ≤ y := (show (0:ℝ) ≤ 1 by norm_num).trans hy.le
    have hk₀ := (hK'val y hy₀).1
    rw [Real.norm_of_nonneg (mul_nonneg hw₀ hk₀)]
    have he : Real.exp (-a*y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le hy₀])
    have hw : W y ≤ 2 := hw₁.trans (by linarith only [he])
    exact mul_le_mul_of_nonneg_right hw hk₀
  have hi₂ : IntegrableOn (fun y => W' y*K y) (Ioi 0) := by
    rw [hsplit,integrableOn_union]
    refine ⟨(integrableOn_const measure_Ioc_lt_top.ne).mono' (hmeasW'.mul hmeasK).aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioc |>.mono fun y hy => (hnear y hy).2.1),?_⟩
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 1).const_mul (4*(a+1))).mono'
      (hmeasW'.mul hmeasK).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with y hy
    have hw := (poisson_positive_weight_far a y ha hy.le).2.2
    have hk := hKval y ((show (0:ℝ) ≤ 1 by norm_num).trans hy.le)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hk.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hk.2.1).trans hw
  have hzero : Tendsto (fun y => W y*K y) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun y : ℝ => 2*B*y) := by fun_prop
    have hlim : Tendsto (fun y : ℝ => 2*B*y) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (h.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Ioc 0 1 := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)), mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with y h₀ h₁
      exact ⟨h₀,h₁⟩
    exact squeeze_zero' (hev.mono fun y hy => (hnear y hy).2.2.1)
      (hev.mono fun y hy => (hnear y hy).2.2.2) hlim
  have htop : Tendsto (fun y => W y*K y) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos ha))
    have hlim : Tendsto (fun y : ℝ => 2*Real.exp (-a*y)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,id_eq,mul_comm _ (-a),mul_zero] using h.const_mul (2:ℝ)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
      exact mul_nonneg (poisson_positive_weight_far a y ha hy).1 (hKval y (by linarith)).1
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
      have hw := poisson_positive_weight_far a y ha hy
      exact (mul_le_of_le_one_right hw.1 (hKval y (by linarith)).2.1).trans hw.2.1
  exact ⟨fun y _ => hK y,hi₁,hi₂,hzero,htop⟩

end Diffuse
