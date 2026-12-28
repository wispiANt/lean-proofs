module

public import Joined.ShiftAverageJets
public import Joined.ShiftStrip
public import Joined.StripJetIntegral
public import Joined.TailProfileJets

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace Window.Pairs
noncomputable section

/-- The integrable spatial derivatives needed for the density in
§32.4, including the extra grid-step factor for consecutive weights.
The bounds are uniform in the offset once the sum coordinate is
translated by that offset. -/
theorem trial_fourier_spatial_inputs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (G : ℝ × ℝ → F)
    (m : ℕ) (hG : ContDiff ℝ (m+1 : ℕ) G)
    (C c d : ℝ) (hc : 0 < c) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hGbound : ∀ i ≤ m+1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i G p‖ ≤ C * Real.exp (-c*p.1^2))
    (hGtail : ∀ t w, 2 ≤ |w| → G (t,w) = G (t,2)) :
    let A := fun p : ℝ × ℝ => ∫ s in Ioc (0 : ℝ) 1,
      (G (p - s • ((0 : ℝ),d)) - G (p.1,2))
    let B := fun p : ℝ × ℝ => A p - A (p-(0,d))
    ContDiff ℝ (m+1 : ℕ) A ∧ ContDiff ℝ (m+1 : ℕ) B ∧
      (∀ i ≤ m+1, Integrable (iteratedFDeriv ℝ i A) (volume.prod volume) ∧
        (∫ p, ‖iteratedFDeriv ℝ i A p‖ ∂(volume.prod volume)) ≤ 12*C*Real.sqrt (Real.pi/c)) ∧
      (∀ i ≤ m, Integrable (iteratedFDeriv ℝ i B) (volume.prod volume) ∧
        (∫ p, ‖iteratedFDeriv ℝ i B p‖ ∂(volume.prod volume)) ≤ 16*C*d*Real.sqrt (Real.pi/c)) := by
  intro A B
  let R (p : ℝ × ℝ) := G p - G (p.1,2)
  have hEval (p : ℝ × ℝ) (s : ℝ) : (p-s • ((0 : ℝ),d)).1 = p.1 := by simp
  have hAdef : A = fun p => ∫ s in Ioc (0 : ℝ) 1, R (p-s • ((0 : ℝ),d)) := by
    funext p
    simp only [A,R,hEval]
  obtain ⟨_,hR,_,hb,hs⟩ := tail_profile_jets G (m+1) hG C c hGbound hGtail
  obtain ⟨ha,hab,hbb⟩ := trial_average_spatial_jets R m hR d (2*C) c hc.le hb
  obtain ⟨hasupp,hbsupp⟩ := trial_average_strip_support R 2 d hd hs
  rw [← hAdef] at ha hab hbb hasupp hbsupp
  have hBs : ContDiff ℝ (m+1 : ℕ) B := ha.sub (ha.comp (contDiff_id.sub contDiff_const))
  refine ⟨ha,hBs,?_,?_⟩
  · intro i hi
    have H := strip_jet_integrable A i (ha.of_le (by exact_mod_cast hi))
      c (2*C) 3 0 hc (by norm_num) (hab i hi)
      (fun p hp => hasupp p (by simp at hp; linarith))
    refine ⟨H.1, H.2.trans_eq ?_⟩
    ring
  · intro i hi
    have hb' (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ i B p‖ ≤ (2*C*d) * Real.exp (-c*p.1^2) := by
      have hp := hbb i hi p
      rw [abs_of_nonneg hd] at hp
      convert hp using 1 <;> ring
    have H := strip_jet_integrable B i (hBs.of_le (by exact_mod_cast (show i ≤ m+1 by omega)))
      c (2*C*d) 4 0 hc (by norm_num) hb'
      (fun p hp => hbsupp p (by simp at hp; linarith))
    refine ⟨H.1, H.2.trans_eq ?_⟩
    ring

end
end Window.Pairs
