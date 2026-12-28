module

public import Chord.CompactEntireFunctionBounds

@[expose] public section

/-! An exponential enclosure from rational Taylor data and an exact
radius, with no numerical bounds added outside the kernel. -/

namespace Chord.Packing.PackedRationalRectangle

theorem exp_neg_centeredSeries_value (n : ℕ) (c : ℚ) {u : PackedRationalRectangle}
    (hu : 0 < u.denominator) {X Y z₀ z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (he : u.value X Y = z₀-z) :
    (centeredSeries n (fun _ => c) u).value X Y = (c : ℝ)*expTaylor n (z₀-z) := by
  rw [centeredSeries_value n (fun _ => c) hu hx hy he]
  simp only [rationalCenteredSeries,expTaylor,Finset.sum_mul,mul_comm (c : ℝ)]

theorem exp_neg_centeredSeries_enclosure (n : ℕ) {c ε error : ℚ} {u : PackedRationalRectangle}
    {X Y z₀ z ρ : ℝ} (hu : 0 < u.denominator) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (he : u.value X Y = z₀-z)
    (hz₀ : 0 ≤ z₀) (hz : 0 ≤ z) (hρ : |z-z₀| ≤ ρ)
    (hCenter : |Real.exp (-z₀)-(c : ℝ)| ≤ (ε : ℝ))
    (hError : ρ^(n+1)/(n+1).factorial+(ε : ℝ)*(∑ j ∈ Finset.range (n+1), ρ^j/j.factorial) ≤
      (error : ℝ)) :
    (⟨centeredSeries n (fun _ => c) u,1+error,error⟩ : Enclosure).ValidAt 1 X Y (Real.exp (-z)) := by
  apply exp_neg_enclosure_of_remainder (centeredSeries_denominator _ _ hu) hz
  rw [exp_neg_centeredSeries_value n c hu hx hy he]
  exact (exp_neg_rationalTaylor_error n hz₀ hz hρ hCenter).trans hError

theorem dampedMoment_centeredSeries_enclosure (k n : ℕ) (c e : ℕ → ℚ) {error : ℚ}
    {u : PackedRationalRectangle} {X Y z₀ z ρ : ℝ} (hu : 0 < u.denominator)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (he : u.value X Y = z₀-z)
    (hz₀ : 0 ≤ z₀) (hz : 0 ≤ z) (hρ : |z-z₀| ≤ ρ)
    (hCoeff : ∀ j ∈ Finset.range (n+1), |dampedMoment (k+j) z₀-(c j : ℝ)| ≤ (e j : ℝ))
    (hError : ρ^(n+1)/((n+1).factorial*(k+n+2 : ℕ))+
      (∑ j ∈ Finset.range (n+1), (ρ^j/j.factorial)*(e j : ℝ)) ≤ (error : ℝ)) :
    (⟨centeredSeries n c u,1/(k+1 : ℕ)+error,error⟩ : Enclosure).ValidAt 1 X Y (dampedMoment k z) := by
  apply dampedMoment_enclosure_of_remainder k (centeredSeries_denominator _ _ hu) hz
  rw [centeredSeries_value n c hu hx hy he]
  exact (dampedMoment_rationalTaylor_error k n c e hz₀ hz hρ hCoeff).trans hError

end Chord.Packing.PackedRationalRectangle
