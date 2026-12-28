module

public import Chord.ChordCurveIntegralDerivative
public import Chord.LowerEOriginIdentify
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology

namespace Chord.AnalyticKernel

noncomputable def curveIntegrationByPartsIntegrand (d : ℕ) (m δ V : ℝ)
    (φ φ' : ℝ → ℝ) (s : ℝ) : ℝ :=
  curveWeight d m δ V s *
    (φ s*(curveW d m V s-1+curveJ m δ s)-kernelRatio m s*φ' s)

theorem hasDerivAt_curve_ratio_product {d : ℕ} (hd : 0 < d)
    {m δ V s φ' : ℝ} {φ : ℝ → ℝ} (hV : 0 ≤ V) (hs : s ≠ 0)
    (hφ : HasDerivAt φ φ' s) :
    HasDerivAt (fun t => kernelRatio m t*φ t*curveWeight d m δ V t)
      (-(curveIntegrationByPartsIntegrand d m δ V φ (fun _ => φ') s)) s := by
  have hT := hasDerivAt_curveWeight_argument (d := d) hd.ne' m δ s hV
  have hg := g_pos m hs
  have hN := curveDenominator_pos d m s hV
  have he : (1-m-δ)*curveWeight d m δ V s-
        (1+1/(d : ℝ))*V*integrand m s*curveWeight d m δ V s/curveDenominator d m V s =
      (1-m-δ)*curveWeight d m δ V s-
        (curveW d m V s/g m s)*integrand m s*curveWeight d m δ V s := by
    unfold curveW curveTau
    field_simp [hg.ne',hN.ne']
  rw [he] at hT
  have h := hasDerivAt_weighted_kernelRatio hs hφ hT
  convert h using 1
  unfold curveIntegrationByPartsIntegrand curveJ
  ring

theorem curve_integration_by_parts_on_halfLine {d : ℕ} (hd : 0 < d)
    {m δ V σ : ℝ} {φ φ' : ℝ → ℝ} (hV : 0 ≤ V) (hσ : σ ≠ 0)
    (hφ : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' (σ*a)) (σ*a))
    (hcont : ContinuousWithinAt (fun a => kernelRatio m (σ*a)*φ (σ*a)*curveWeight d m δ V (σ*a)) (Ici 0) 0)
    (hlim : Tendsto (fun a => kernelRatio m (σ*a)*φ (σ*a)*curveWeight d m δ V (σ*a)) atTop (𝓝 0))
    (hint : IntegrableOn (fun a => curveIntegrationByPartsIntegrand d m δ V φ φ' (σ*a)) (Ioi 0)) :
    (∫ a in Ioi 0, curveIntegrationByPartsIntegrand d m δ V φ φ' (σ*a)) = 0 := by
  let F (a : ℝ) := kernelRatio m (σ*a)*φ (σ*a)*curveWeight d m δ V (σ*a)
  let D (a : ℝ) := (-σ)*curveIntegrationByPartsIntegrand d m δ V φ φ' (σ*a)
  have hD (a : ℝ) (ha : a ∈ Ioi (0 : ℝ)) : HasDerivAt F (D a) a := by
    have hs := mul_ne_zero hσ (ne_of_gt (mem_Ioi.mp ha))
    have h := (hasDerivAt_curve_ratio_product hd (m := m) (δ := δ) hV hs (hφ a ha)).comp a
      ((hasDerivAt_id a).const_mul σ)
    have he : curveIntegrationByPartsIntegrand d m δ V φ (fun _ => φ' (σ*a)) (σ*a) =
        curveIntegrationByPartsIntegrand d m δ V φ φ' (σ*a) := rfl
    convert h using 1
    · rfl
    · unfold D
      rw [he]
      simp only [id_eq,mul_one]
      ring

  have hI : IntegrableOn D (Ioi (0 : ℝ)) := hint.const_mul _
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hD hI hlim
  change (∫ a in Ioi 0, D a) = 0-F 0 at h
  have h0 : F 0 = 0 := by simp [F,kernelRatio,g]
  rw [h0,sub_zero] at h
  unfold D at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hσ)

end Chord.AnalyticKernel
