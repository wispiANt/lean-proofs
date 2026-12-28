module

public import Chord.ChordCurveSlopeBound

@[expose] public section

/-! The pointwise second differential in the deficit and variance
coordinates, with the mean fixed. -/

namespace Chord.AnalyticKernel

theorem hasDerivAt_curveTau_variance (d : ℕ) (m s : ℝ) {V W r : ℝ} (hV : 0 ≤ V+r*W) :
    HasDerivAt (fun t => curveTau d m (V+t*W) s)
      (-(W/(d : ℝ))*(curveTau d m (V+r*W) s)^2) r := by
  let N (t : ℝ) := curveDenominator d m (V+t*W) s
  have hN : HasDerivAt N ((W/(d : ℝ))*g m s) r := by
    have h := ((((hasDerivAt_id r).mul_const W).const_add V).div_const (d : ℝ)
      |>.mul_const (g m s)).const_add 1
    simpa only [N,curveDenominator,id_eq,one_mul] using h
  have hpos := curveDenominator_pos d m s hV
  have h := (hasDerivAt_const r (g m s)).div hN hpos.ne'
  convert h using 1
  · rfl
  · unfold curveTau N
    field_simp [hpos.ne']
    ring

end Chord.AnalyticKernel
