module

public import Chord.ChordClosingGammaBounds

@[expose] public section

namespace Chord

theorem chord_closing_gamma_fraction_eq {b D Vi c f e q : ℝ}
    (hD : D ≠ 0) (hVi : Vi ≠ 0) (hhat : Vi+f*c*e ≠ 0) :
    let t := c*e/Vi
    let Vhat := Vi+f*c*e
    ((1-b+q)*Vi-c*e*D)/(D*Vhat) = ((1-b+q)/D-t)/(1+f*t) := by
  intro t Vhat
  have hden : 1+f*t ≠ 0 := by
    have he : (1+f*t)*Vi = Vhat := by
      unfold t Vhat
      field_simp [hVi] <;> ring
    intro hz
    apply hhat
    change Vhat = 0
    rw [← he,hz,zero_mul]
  dsimp only [t,Vhat] at hden ⊢
  field_simp [hD,hVi,hhat,hden] <;> ring

theorem chord_closing_gamma_unit_lower {b D r t f γ : ℝ}
    (hD : 0 < D) (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) (htr : t ≤ r) (hnum : 0 ≤ 1-b-r*D)
    (hγ : γ = ((1-b)/D-t)/(1+f*t)) :
    (1-b-r*D)/(1+r) ≤ γ*D := by
  have hr := chord_gamma_lower_of_quotient hf.1 hf.2 ht htr hD.le hnum
    (show 1-b-r*D ≤ 1-b-r*D from le_rfl)
  have htD : 0 < 1+f*t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hf.1 ht)
  rw [hγ]
  have h : ((1-b)/D-t)/(1+f*t)*D = (1-b-t*D)/(1+f*t) := by
    field_simp [hD.ne',htD.ne']
  exact h.symm ▸ hr

end Chord
