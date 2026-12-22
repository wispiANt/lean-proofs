module

public import EH26.ParamCompare

/-! Simultaneous choices for the many-band transcript at every
sufficiently large dyadic exponent. -/

@[expose] public section
namespace EH26.Param
open Erdos838.Extraction Registers

theorem selection (k B C : Nat) :
    Eventually fun d => ∀ (S : Band.Source k d) (X : Type) (s : Laws.Source X k d)
      (w : s.Sample), s.F = S.F → s.times.length ≤ S.F.q*(C*cutoff d) →
      (∀ i ∈ s.times, ∀ x, Occurs s.L x → s.cell i x < d^2) →
      Nonempty (Comparison s w B C) → ∀ D, s.Calibrated D →
        0 < sampleSize d ∧ sampleSize d ≤ s.F.q ∧ s.Quiet w D (sampleSize d) := by
  apply (((cost_bound k B (C^5)).and (padded C)).and ((enough_bands k).and (grows 1))).map
  intro d h S X s w frame clock a l D cal
  obtain ⟨⟨b,p⟩,g,j⟩ := h
  obtain ⟨u⟩ := l
  have t : s.times.length ≤ d^3 := by
    apply Nat.le_trans clock
    rw [Nat.pow_succ,Nat.mul_comm (d^2)]
    exact Nat.mul_le_mul (source_bounds S).2 p
  have enough : sampleSize d ≤ s.F.q := by rw [frame]; exact (g S).2
  exact ⟨(g S).1,enough,quiet s w cal j.1 t a (by rw [frame]; exact b S)
    (u.bound enough)⟩

end EH26.Param
