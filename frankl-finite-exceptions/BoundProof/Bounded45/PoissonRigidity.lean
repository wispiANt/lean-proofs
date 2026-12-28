module

public import BoundProof.Bounded45.PoissonBenchmark
public import BoundProof.Bounded45.Inputs

@[expose] public section

/-! Applying the equality case of (I_P) to the second limit of §6. -/

open MeasureTheory

namespace Bounded45
universe u

set_option maxHeartbeats 600000 in
/-- A lower-tail probability at the original benchmark rules out drift arising
from weighted mass at zero and forces the remaining intensity to live at one. -/
theorem poissonLimit_noDrift {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hIP : InequalityIP.{u})
    {c lam q : ℝ} (hc : 1 < c) (hlam : 0 < lam) (hq : 0 ≤ q)
    (ν : Measure ℝ) (hsupp : ∀ᵐ w ∂ν, w ∈ Set.Ioc (0 : ℝ) 1)
    (hfin : Integrable (fun w => w) ν)
    (S : Ω → ℝ) (hlaw : Chord.PoissonSum P c ν S)
    (hb : 0 ≤ (∫ w, w ∂ν) - (lam + (c - 1) * q))
    (hle : Chord.Vinf c lam ≤ P.real {ω | S ω ≤ (∫ w, w ∂ν) - (lam + (c - 1) * q)}) :
    q = 0 ∧ ∀ᵐ w ∂ν, w = 1 := by
  have hshift : 0 ≤ (c - 1) * q := mul_nonneg (sub_nonneg.mpr hc.le) hq
  have hpos : 0 < lam + (c - 1) * q := add_pos_of_pos_of_nonneg hlam hshift
  have h := hIP P hc hpos ν hsupp hfin S hlaw hb
  dsimp only at h
  have hq₀ : q = 0 := by
    by_contra hne
    have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hne)
    have hlt : lam < lam + (c - 1) * q := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hc) hq')
    exact (poissonBenchmark_strictAntiOn hc hlam hpos hlt).not_ge (hle.trans h.1)
  have heq : Chord.Vinf c (lam + (c - 1) * q) = Chord.Vinf c lam := by
    rw [hq₀, mul_zero, add_zero]
  exact ⟨hq₀, h.2 (h.1.antisymm (heq.le.trans hle))⟩

end Bounded45
