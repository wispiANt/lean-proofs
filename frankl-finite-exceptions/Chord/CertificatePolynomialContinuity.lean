module

public import Chord.CertificatePolynomial
public import Chord.CompactMomentTaylor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Continuity of the real evaluation of a certificate polynomial. -/

namespace Chord

theorem continuous_dampedMoment (k : ℕ) : Continuous (dampedMoment k) := by
  unfold dampedMoment
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

namespace Packing.PackedRationalRectangle.CertificatePolynomial

theorem continuous_realValue {ι : Type} {α : Type*} [TopologicalSpace α] (p : CertificatePolynomial ι)
    {f : α → ι → ℝ} (hf : ∀ i, Continuous fun x => f x i) :
    Continuous fun x => p.realValue (f x) := by
  induction p with
  | input i => exact hf i
  | scalar c => exact continuous_const
  | add p q hp hq => exact hp.add hq
  | neg p hp => exact hp.neg
  | mul p q hp hq => exact hp.mul hq

end Packing.PackedRationalRectangle.CertificatePolynomial
end Chord
