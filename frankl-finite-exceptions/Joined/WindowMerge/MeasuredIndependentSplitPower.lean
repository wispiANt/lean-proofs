module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Joined.WindowMerge.IndependentSplitPower

@[expose] public section

open MeasureTheory Set

namespace WindowMerge

noncomputable section

private theorem bounded_abs_rpow_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (B r : ℝ) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) (hr : 0 ≤ r) :
    Integrable (fun x => |f x|^r) μ := by
  apply (integrable_const (B^r : ℝ)).mono'
    ((Real.continuous_rpow_const hr).measurable.comp (continuous_abs.measurable.comp hf)).aestronglyMeasurable
  filter_upwards [hb] with x hx
  change ‖|f x| ^ r‖ ≤ B ^ r
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) hx hr

private theorem measured_abs_power_from_second {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (B : ℝ) (hb : ∀ᵐ x ∂μ, |f x| ≤ B)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr₂ : r ≤ 2) :
    (∫ x, |f x|^r ∂μ) ≤ (∫ x, (f x)^2 ∂μ)^(r/2) := by
  have hi₂ : Integrable (fun x => (f x)^2) μ := by
    simpa only [Real.rpow_two, sq_abs] using
      (bounded_abs_rpow_integrable hf B 2 hb (by norm_num))
  have hiᵣ := bounded_abs_rpow_integrable hf B r hb hr₀
  have he (x : Ω) : ((f x)^2)^(r/2) = |f x|^r := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  have hcont : ContinuousOn (fun x : ℝ => x^(r/2)) (Ici 0) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ r/2)).continuousOn
  have hnon : ∀ᵐ x ∂μ, (f x)^2 ∈ Ici (0:ℝ) := Filter.Eventually.of_forall fun _ => mem_Ici.mpr (sq_nonneg _)
  have hcomp : Integrable ((fun x : ℝ => x^(r/2)) ∘ (fun x => (f x)^2)) μ := by
    change Integrable (fun x => ((f x)^2)^(r/2)) μ
    simpa only [Function.comp_apply, he] using hiᵣ
  simpa only [he] using
    (Real.concaveOn_rpow (show 0 ≤ r/2 by linarith) (show r/2 ≤ 1 by linarith)).le_map_integral
      hcont isClosed_Ici hnon hi₂ hcomp

/-- The independent reference sum in the continuous split experiment costs
the two raw powers plus an error depending only on the second moments. -/
theorem measured_independent_split_power {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (g : Ω' → ℝ) (hf : Measurable f) (hg : Measurable g)
    (B C p : ℝ) (hb : ∀ x, |f x| ≤ B) (hc : ∀ y, |g y| ≤ C) (hp : 2 ≤ p) (hp₃ : p ≤ 3) :
    (∫ z, |f z.1+g z.2|^p ∂μ.prod ν) ≤
      (∫ x, |f x|^p ∂μ)+(∫ y, |g y|^p ∂ν)+
        24*((∫ x, (f x)^2 ∂μ)+(∫ y, (g y)^2 ∂ν))^(p/2) := by
  let V := ∫ x, (f x)^2 ∂μ
  let W := ∫ y, (g y)^2 ∂ν
  let M (r : ℝ) := ∫ x, |f x|^r ∂μ
  let N (r : ℝ) := ∫ y, |g y|^r ∂ν
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hW : 0 ≤ W := integral_nonneg fun _ => sq_nonneg _
  have hM (r : ℝ) : 0 ≤ M r := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hN (r : ℝ) : 0 ≤ N r := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hfi (r : ℝ) (hr : 0 ≤ r) := bounded_abs_rpow_integrable (μ := μ) hf B r (Filter.Eventually.of_forall hb) hr
  have hgi (r : ℝ) (hr : 0 ≤ r) := bounded_abs_rpow_integrable (μ := ν) hg C r (Filter.Eventually.of_forall hc) hr
  have hm (r : ℝ) (hr₀ : 0 ≤ r) (hr₂ : r ≤ 2) : M r ≤ (V+W)^(r/2) :=
    (measured_abs_power_from_second μ hf B (Filter.Eventually.of_forall hb) r hr₀ hr₂).trans
      (Real.rpow_le_rpow hV (le_add_of_nonneg_right hW) (by linarith))
  have hn (r : ℝ) (hr₀ : 0 ≤ r) (hr₂ : r ≤ 2) : N r ≤ (V+W)^(r/2) :=
    (measured_abs_power_from_second ν hg C (Filter.Eventually.of_forall hc) r hr₀ hr₂).trans
      (Real.rpow_le_rpow hW (le_add_of_nonneg_left hV) (by linarith))
  have hmix : M (p-1)*N 1+M 1*N (p-1) ≤ 2*(V+W)^(p/2) := by
    have h₁ := mul_le_mul (hm (p-1) (by linarith) (by linarith))
      (hn 1 (by norm_num) (by norm_num)) (hN 1) (Real.rpow_nonneg (add_nonneg hV hW) _)
    have h₂ := mul_le_mul (hm 1 (by norm_num) (by norm_num))
      (hn (p-1) (by linarith) (by linarith)) (hN (p-1)) (Real.rpow_nonneg (add_nonneg hV hW) _)
    have hmul : (V+W)^((p-1)/2)*(V+W)^((1:ℝ)/2) = (V+W)^(p/2) := by
      by_cases hz : V+W = 0
      · rw [hz]
        simp [Real.zero_rpow (show (p-1)/2 ≠ 0 by linarith),
          Real.zero_rpow (show p/2 ≠ 0 by linarith)]
      · rw [← Real.rpow_add (lt_of_le_of_ne (add_nonneg hV hW) (Ne.symm hz))]
        congr 1
        ring
    rw [hmul] at h₁
    rw [mul_comm ((V+W)^((1:ℝ)/2)), hmul] at h₂
    linarith only [h₁, h₂]
  let A (z : Ω × Ω') := |f z.1|^p
  let D (z : Ω × Ω') := |g z.2|^p
  let E (z : Ω × Ω') := |f z.1|^(p-1)*|g z.2|
  let H (z : Ω × Ω') := |f z.1| * |g z.2|^(p-1)
  have hA : Integrable A (μ.prod ν) :=
    (measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable (hfi p (by linarith))
  have hD : Integrable D (μ.prod ν) :=
    (measurePreserving_snd (μ := μ) (ν := ν)).integrable_comp_of_integrable (hgi p (by linarith))
  have hE : Integrable E (μ.prod ν) := by
    have h := (hfi (p-1) (by linarith)).mul_prod (hgi 1 (by norm_num))
    simpa only [E, Real.rpow_one] using h
  have hH : Integrable H (μ.prod ν) := by
    have h := (hfi 1 (by norm_num)).mul_prod (hgi (p-1) (by linarith))
    simpa only [H, Real.rpow_one] using h
  have hi : Integrable (fun z => |f z.1+g z.2|^p) (μ.prod ν) :=
    bounded_abs_rpow_integrable ((hf.comp measurable_fst).add (hg.comp measurable_snd))
      (B+C) p (Filter.Eventually.of_forall fun z =>
        (abs_add_le _ _).trans (add_le_add (hb z.1) (hc z.2))) (by linarith)
  refine (integral_mono hi ((hA.add hD).add ((hE.add hH).const_mul 12))
    (fun z => abs_add_rpow_split (f z.1) (g z.2) p hp hp₃)).trans ?_
  change (∫ z, (A z + D z) + 12*(E z + H z) ∂μ.prod ν) ≤ _
  have hAD : Integrable (fun z => A z+D z) (μ.prod ν) := hA.add hD
  have hEH : Integrable (fun z => E z+H z) (μ.prod ν) := hE.add hH
  have hscaled : Integrable (fun z => (12:ℝ)*(E z+H z)) (μ.prod ν) := hEH.const_mul 12
  rw [integral_add hAD hscaled, integral_add hA hD, integral_const_mul, integral_add hE hH]
  have hAi : (∫ z, A z ∂μ.prod ν) = M p := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using
      (integral_fun_fst (μ := μ) (ν := ν) (fun x => |f x|^p))
  have hDi : (∫ z, D z ∂μ.prod ν) = N p := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using
      (integral_fun_snd (μ := μ) (ν := ν) (fun y => |g y|^p))
  have hEi : (∫ z, E z ∂μ.prod ν) = M (p-1)*N 1 := by
    simpa only [M, N, Real.rpow_one] using
      (integral_prod_mul (μ := μ) (ν := ν) (fun x => |f x|^(p-1)) (fun y => |g y|))
  have hHi : (∫ z, H z ∂μ.prod ν) = M 1*N (p-1) := by
    simpa only [M, N, Real.rpow_one] using
      (integral_prod_mul (μ := μ) (ν := ν) (fun x => |f x|) (fun y => |g y|^(p-1)))
  rw [hAi, hDi, hEi, hHi]
  change M p+N p+12*(M (p-1)*N 1+M 1*N (p-1)) ≤ M p+N p+24*(V+W)^(p/2)
  linarith only [hmix]

end
end WindowMerge
