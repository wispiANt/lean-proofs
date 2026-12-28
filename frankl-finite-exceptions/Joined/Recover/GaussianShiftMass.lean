module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Joined.Recover.GaussianBridgeProduct

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Diffuse
open scoped Topology ENNReal

namespace Window.Recover

private theorem gaussian_shift_pdf {m R x : ℝ} (hm : |m| ≤ 1) (hx : |x| ≤ R) :
    gaussianPDFReal m 1 x ≤ Real.exp R * gaussianPDFReal 0 1 x := by
  have h : x*m ≤ R := (le_abs_self _).trans
    (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg x) hm).trans hx)
  have he : -(x-m)^2/2 ≤ R+(-x^2/2) := by nlinarith only [h,sq_nonneg m]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [mul_left_comm (Real.exp R),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

private theorem gaussian_shift_one_dim {m R : ℝ} (hm : |m| ≤ 1) (A : Set ℝ)
    (hA : MeasurableSet A) :
    gaussianReal m 1 A ≤ ENNReal.ofReal (Real.exp R)*gaussianReal 0 1 A+
      gaussianReal 0 1 {x | R-1 < |x|} := by
  let K := Icc (-R) R
  have hK : MeasurableSet K := measurableSet_Icc
  have h₁ : gaussianReal m 1 (A ∩ K) ≤ ENNReal.ofReal (Real.exp R)*gaussianReal 0 1 A := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,gaussianReal_of_var_ne_zero _ one_ne_zero,
      withDensity_apply _ (hA.inter hK),withDensity_apply _ hA]
    rw [← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
    refine (setLIntegral_mono' (hA.inter hK) ?_).trans (lintegral_mono_set inter_subset_left)
    intro x hx
    change ENNReal.ofReal (gaussianPDFReal m 1 x) ≤
      ENNReal.ofReal (Real.exp R)*ENNReal.ofReal (gaussianPDFReal 0 1 x)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (gaussian_shift_pdf hm (abs_le.mpr hx.2))
  have h₂ : gaussianReal m 1 Kᶜ ≤ gaussianReal 0 1 {x | R-1 < |x|} := by
    have he : (gaussianReal 0 1).map (fun x => x+m) = gaussianReal m 1 := by
      simpa only [zero_add] using (gaussianReal_map_add_const (μ := 0) (v := 1) m)
    rw [← he,Measure.map_apply (by fun_prop) hK.compl]
    apply measure_mono
    intro x hx
    have hAbs : R < |x+m| := lt_of_not_ge fun ha => hx (abs_le.mp ha)
    change R-1 < |x|
    linarith only [hAbs,abs_add_le x m,hm]
  have hSub : A ⊆ (A ∩ K) ∪ Kᶜ := by
    intro x hx
    by_cases hy : x ∈ K
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr hy
  exact ((measure_mono hSub).trans (measure_union_le _ _)).trans (add_le_add h₁ h₂)

private theorem gaussian_shift_product {V : Type*} [MeasurableSpace V]
    (ν : Measure V) [IsProbabilityMeasure ν] {m R : ℝ} (hm : |m| ≤ 1) (A : Set (ℝ × V))
    (hA : MeasurableSet A) :
    ((gaussianReal m 1).prod ν) A ≤ ENNReal.ofReal (Real.exp R)*((gaussianReal 0 1).prod ν) A+
      gaussianReal 0 1 {x | R-1 < |x|} := by
  rw [Measure.prod_apply_symm hA,Measure.prod_apply_symm hA]
  let c := ENNReal.ofReal (Real.exp R)
  let b := gaussianReal 0 1 {x | R-1 < |x|}
  have hSec : Measurable (fun y : V => gaussianReal 0 1 ((fun x : ℝ => (x,y)) ⁻¹' A)) :=
    measurable_measure_prodMk_right hA
  refine (lintegral_mono fun y => gaussian_shift_one_dim (R := R) hm _ (hA.preimage (by fun_prop))).trans_eq ?_
  rw [lintegral_add_left (hSec.const_mul c),lintegral_const_mul _ hSec,lintegral_const,
    measure_univ,mul_one]

/-- A dimension-independent change-of-measure estimate for shifts of
Euclidean standard Gaussians. -/
theorem gaussian_shift_mass {n : ℕ} (h : Vec n) (hh : ‖h‖ ≤ 1) {R : ℝ} (hR : 1 ≤ R)
    (A : Set (Vec n)) (hA : MeasurableSet A) :
    (stdGaussian (Vec n)).real ((fun g => g+h) ⁻¹' A) ≤
      Real.exp R*(stdGaussian (Vec n)).real A+(gaussianReal 0 1).real {x | R-1 < |x|} := by
  by_cases hz : h = 0
  · simp only [hz,add_zero,Set.preimage_id']
    have hc : 1 ≤ Real.exp R := Real.one_le_exp (zero_le_one.trans hR)
    linarith only [le_mul_of_one_le_left (measureReal_nonneg (μ := stdGaussian (Vec n)) (s := A)) hc,
      measureReal_nonneg (μ := gaussianReal 0 1) (s := {x | R-1 < |x|})]
  let m := ‖h‖
  let u := m⁻¹ • h
  have hm : 0 < m := norm_pos_iff.mpr hz
  have hu : ‖u‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hm.le),inv_mul_cancel₀ hm.ne']
  have he : m • u = h := by
    unfold u
    rw [smul_smul,mul_inv_cancel₀ hm.ne',one_smul]
  let B := bridgeCombine u ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (bridgeCombine_continuous u).measurable
  let ν := stdGaussian (bridgeOrthogonal u)
  have hn := bridge_gaussian_product u hu
  have hMap : (stdGaussian (Vec n)).map (fun g => g+h) = ((gaussianReal m 1).prod ν).map (bridgeCombine u) := by
    rw [← hn.map_eq,Measure.map_map (by fun_prop) (bridgeCombine_continuous u).measurable]
    have hf : (fun g : Vec n => g+h) ∘ bridgeCombine u =
        bridgeCombine u ∘ Prod.map (fun t : ℝ => t+m) id := by
      funext x
      change x.1 • u+(x.2 : Vec n)+h = (x.1+m) • u+(x.2 : Vec n)
      rw [add_smul,he]
      abel
    have hAdd : Measurable (fun t : ℝ => t+m) := by fun_prop
    have hF : Measurable (Prod.map (fun t : ℝ => t+m) (id : bridgeOrthogonal u → bridgeOrthogonal u)) :=
      hAdd.prodMap measurable_id
    rw [hf,← Measure.map_map (bridgeCombine_continuous u).measurable hF,
      ← Measure.map_prod_map _ _ hAdd measurable_id,Measure.map_id,gaussianReal_map_add_const,zero_add]
  have hb := gaussian_shift_product ν (R := R) (show |m| ≤ 1 by rwa [abs_of_nonneg hm.le]) B hB
  have hBase : ((gaussianReal 0 1).prod ν) B = stdGaussian (Vec n) A := by
    rw [← hn.map_eq,Measure.map_apply (bridgeCombine_continuous u).measurable hA]
  have hv : ((stdGaussian (Vec n)).map (fun g => g+h)) A = (((gaussianReal m 1).prod ν).map (bridgeCombine u)) A := congrArg (fun μ : Measure (Vec n) => μ A) hMap
  rw [Measure.map_apply (by fun_prop) hA,Measure.map_apply (bridgeCombine_continuous u).measurable hA] at hv
  rw [hBase,← hv] at hb
  have heTop : ENNReal.ofReal (Real.exp R)*(stdGaussian (Vec n)) A+
      gaussianReal 0 1 {x | R-1 < |x|} ≠ ∞ := by finiteness
  have hReal := ENNReal.toReal_mono heTop hb
  rw [ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hReal
  exact hReal

end Window.Recover
