module

public import Chord.PackedTaylorPolynomial
public import Chord.CompactTaylorRationalError

@[expose] public section

/-! Centered Taylor enclosures for the exponential and the moments
used to construct the two compact kernel numerators. -/

namespace Chord.Packing.PackedRationalRectangle

def centeredSeries (n : ℕ) (c : ℕ → ℚ) (u : PackedRationalRectangle) : PackedRationalRectangle :=
  rationalHorner (List.ofFn (fun j : Fin (n+1) => c j/(j.val.factorial : ℚ))) u

theorem centeredSeries_denominator (n : ℕ) (c : ℕ → ℚ) {u : PackedRationalRectangle}
    (hu : 0 < u.denominator) : 0 < (centeredSeries n c u).denominator :=
  rationalHorner_denominator _ _ hu

theorem centeredSeries_value (n : ℕ) (c : ℕ → ℚ) {u : PackedRationalRectangle}
    (hu : 0 < u.denominator) {X Y z₀ z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (he : u.value X Y = z₀-z) :
    (centeredSeries n c u).value X Y = rationalCenteredSeries n c z₀ z := by
  unfold centeredSeries rationalCenteredSeries
  rw [rationalHorner_value _ _ hu hx hy,he,realHorner_ofFn (n+1) (fun j => c j/(j.factorial : ℚ))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Rat.cast_div,Rat.cast_natCast]
  ring

end Chord.Packing.PackedRationalRectangle
