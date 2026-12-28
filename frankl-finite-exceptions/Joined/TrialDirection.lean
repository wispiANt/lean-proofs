module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace Window.Pairs
noncomputable section

/-- A directional derivative commutes with the grid average in §32.4. -/
theorem trial_average_directional {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (G : ℝ × ℝ → F) (hG : ContDiff ℝ 1 G) (C d : ℝ)
    (hC : ∀ p, ‖fderiv ℝ G p‖ ≤ C) (p u : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => ∫ s in Ioc (0 : ℝ) 1, G (q-s • ((0 : ℝ),d))) p u =
      ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ G (p-s • ((0 : ℝ),d)) u := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let A (q : ℝ × ℝ) (s : ℝ) := G (q - s • ((0 : ℝ),d))
  let B (q : ℝ × ℝ) (s : ℝ) := fderiv ℝ G (q - s • ((0 : ℝ),d))
  have hc (q : ℝ × ℝ) : Continuous (A q) := by
    dsimp [A]
    have := hG.continuous
    fun_prop
  have hB (q : ℝ × ℝ) : Continuous (B q) := by
    dsimp [B]
    exact hG.continuous_fderiv (by norm_num) |>.comp (by fun_prop)
  have hi : Integrable (B p) μ := by
    have h := (hB p).intervalIntegrable (μ := volume) 0 1
    exact h.1
  have hderiv : HasFDerivAt (fun q => ∫ s, A q s ∂μ) (∫ s, B p s ∂μ) p := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun _ => C)
      (by simp)
    · exact Filter.Eventually.of_forall (fun q => (hc q).aestronglyMeasurable)
    · exact ((hc p).intervalIntegrable (μ := volume) 0 1).1
    · exact (hB p).aestronglyMeasurable
    · exact ae_of_all _ fun s q _ => hC _
    · exact integrableOn_const (by simp)
    · apply ae_of_all
      intro s q _
      have hg := (hG.differentiable (by norm_num) (q-s • ((0 : ℝ),d))).hasFDerivAt
      simpa only [A, B, Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
        hg.comp q ((hasFDerivAt_id q).sub_const (s • ((0 : ℝ), d)))
  change fderiv ℝ (fun q => ∫ s, A q s ∂μ) p u = ∫ s, B p s u ∂μ
  rw [hderiv.fderiv, ContinuousLinearMap.integral_apply hi]

/-- Differentiation preserves the common Fourier line term of a
profile with a constant sum-coordinate tail. -/
theorem trial_directional_tail {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : ℝ × ℝ → F) (hG : ContDiff ℝ 1 G)
    (hT : ∀ t w, 2 ≤ |w| → G (t,w) = G (t,2)) (u : ℝ × ℝ) :
    ∀ t w, 2 ≤ |w| →
      fderiv ℝ G (t,w) u = fderiv ℝ G (t,2) u := by
  let T (p : ℝ × ℝ) := G (p.1,2)
  have hTc : ContDiff ℝ 1 T := hG.comp (contDiff_fst.prodMk contDiff_const)
  have hlocal (t w : ℝ) (hw : 2 < |w|) : fderiv ℝ G (t,w) = fderiv ℝ T (t,w) := by
    have ho : IsOpen {p : ℝ × ℝ | 2 < |p.2|} := isOpen_lt continuous_const continuous_snd.abs
    have he : G =ᶠ[𝓝 (t,w)] T := by
      filter_upwards [ho.mem_nhds hw] with p hp
      exact hT p.1 p.2 (show 2 < |p.2| from hp).le
    exact he.fderiv_eq
  have heq (t w : ℝ) : fderiv ℝ T (t,w) = fderiv ℝ T (t,2) := by
    let π : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let S (x : ℝ) := G (x,2)
    have hS : Differentiable ℝ S := (hG.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
    change fderiv ℝ (S ∘ π) (t,w) = fderiv ℝ (S ∘ π) (t,2)
    rw [fderiv_comp _ (hS t) π.differentiableAt, fderiv_comp _ (hS t) π.differentiableAt,
      π.fderiv, π.fderiv]
    rfl
  have hext (t w : ℝ) (hw : 2 ≤ |w|) : fderiv ℝ G (t,w) = fderiv ℝ T (t,w) := by
    have hc : IsClosed {s : ℝ | fderiv ℝ G (t,s) = fderiv ℝ T (t,s)} :=
      isClosed_eq ((hG.continuous_fderiv (by norm_num)).comp (by fun_prop))
        ((hTc.continuous_fderiv (by norm_num)).comp (by fun_prop))
    rcases le_abs.mp hw with h | h
    · refine (closure_minimal (s := Ioi (2:ℝ)) ?_ hc) (by rwa [closure_Ioi])
      intro s hs
      exact hlocal t s ((mem_Ioi.mp hs).trans_le (le_abs_self s))
    · have hh : w ≤ -2 := by linarith
      refine (closure_minimal (s := Iio (-2:ℝ)) ?_ hc) (by rwa [closure_Iio])
      intro s hs
      exact hlocal t s (by rw [abs_of_neg (by linarith [mem_Iio.mp hs])]; linarith [mem_Iio.mp hs])
  intro t w hw
  rw [hext t w hw, heq t w, ← hext t 2 (by norm_num)]

end
end Window.Pairs
