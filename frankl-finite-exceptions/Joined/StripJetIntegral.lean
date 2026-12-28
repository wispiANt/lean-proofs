module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Joined.TrialStrip

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace Window.Pairs
noncomputable section

/-- The spatial derivative jets of a smooth strip-supported remainder
have integrable norms with the same explicit strip estimate. -/
theorem strip_jet_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (i : ℕ) (hf : ContDiff ℝ i f)
    (c C R center : ℝ) (hc : 0 < c) (hR : 0 ≤ R)
    (hB : ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ C * Real.exp (-c*p.1^2))
    (hzero : ∀ p, R < |p.2-center| → f p = 0) :
    Integrable (iteratedFDeriv ℝ i f) (volume.prod volume) ∧
      (∫ p, ‖iteratedFDeriv ℝ i f p‖ ∂(volume.prod volume)) ≤
        C * Real.sqrt (Real.pi/c) * (2*R) := by
  let g := iteratedFDeriv ℝ i f
  have hg : Continuous g := hf.continuous_iteratedFDeriv le_rfl
  have hs (p : ℝ × ℝ) (hp : R < |p.2-center|) : g p = 0 := by
    have ho : IsOpen {q : ℝ × ℝ | R < |q.2-center|} :=
      isOpen_lt continuous_const ((continuous_snd.sub continuous_const).abs)
    have he : f =ᶠ[𝓝 p] (fun _ => (0 : F)) := by
      filter_upwards [ho.mem_nhds hp] with q hq using hzero q hq
    have hh := (he.iteratedFDeriv ℝ i).eq_of_nhds
    simpa [g] using hh
  have H := trial_strip_integrable (fun p => ‖g p‖) hg.norm.measurable
    c C R center hc hR (fun t w => by simpa using hB (t,w))
    (fun t w hw => by rw [hs (t,w) hw, norm_zero])
  exact ⟨(integrable_norm_iff hg.aestronglyMeasurable).mp H.1, by simpa using H.2⟩

end
end Window.Pairs
