module

public import Chord.ChordClosingGammaBounds

@[expose] public section

/-! Elementary real lower bounds consumed by the rational comparisons
in the final chord step. -/

namespace Chord

theorem chord_gamma_alpha_two_numerator {a b z r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 < 1-a-b) (hz : z ≤ r) :
    1+a/(1-a)-r ≤ (1-b)/(1-a-b)-z := by
  have ha' : 0 < 1-a := by linarith only [hD,hb]
  have hRatio : a/(1-a) ≤ a/(1-a-b) :=
    div_le_div_of_nonneg_left ha hD (by linarith only [hb])
  have he : (1-b)/(1-a-b) = 1+a/(1-a-b) := by
    field_simp [hD.ne']
    ring
  rw [he]
  linarith only [hRatio,hz]

end Chord
