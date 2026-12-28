module

public import Chord.PackedRectangleEnclosures
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Coordinate and product ranges in homogeneous rectangle variables. -/

namespace Chord.Packing.PackedRationalRectangle

def boxCoordinate (lo hi : ℚ) (i : Fin 2) : Enclosure :=
  ⟨coordinate lo hi i,max |lo| |hi|,0⟩

theorem normalized_coordinate_between {lo hi X : ℝ} (hlo : lo ≤ hi) (hx : 0 ≤ X) :
    lo ≤ (lo+hi*X)/(1+X) ∧ (lo+hi*X)/(1+X) ≤ hi := by
  have hD : 0 < 1+X := by positivity
  constructor
  · apply (le_div_iff₀ hD).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlo hx]
  · apply (div_le_iff₀ hD).mpr
    linarith only [hlo]

theorem boxCoordinate_valid (lo hi : ℚ) (i : Fin 2) {s X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (boxCoordinate lo hi i).ValidAt s X Y
      (if i=0 then ((lo : ℝ)+(hi : ℝ)*X)/(1+X) else ((lo : ℝ)+(hi : ℝ)*Y)/(1+Y)) := by
  refine ⟨Nat.mul_pos lo.den_pos hi.den_pos,?_⟩
  rw [boxCoordinate,value_coordinate lo hi i hx hy]
  apply RationalError.exactInput
  have h (Z : ℝ) (hz : 0 ≤ Z) : |((lo : ℝ)+(hi : ℝ)*Z)/(1+Z)| ≤ (max |lo| |hi| : ℚ) := by
    let M := (max |lo| |hi| : ℚ)
    have hM₁ : |(lo : ℝ)| ≤ (M : ℝ) := by exact_mod_cast le_max_left |lo| |hi|
    have hM₂ : |(hi : ℝ)| ≤ (M : ℝ) := by exact_mod_cast le_max_right |lo| |hi|
    have hDen : 0 < 1+Z := by positivity
    rw [abs_div,abs_of_pos hDen]
    apply (div_le_iff₀ hDen).mpr
    have hbar := (abs_add_le (lo : ℝ) ((hi : ℝ)*Z)).trans (by rw [abs_mul,abs_of_nonneg hz])
    have hhi := mul_le_mul_of_nonneg_right hM₂ hz
    linarith only [hbar,hM₁,hhi]
  split
  · exact h X hx
  · exact h Y hy

theorem centered_coordinate_radius {lo hi z center radius : ℝ}
    (hz : lo ≤ z ∧ z ≤ hi) (h₀ : center-lo ≤ radius) (h₁ : hi-center ≤ radius) :
    |z-center| ≤ radius := by
  exact abs_le.mpr ⟨by linarith only [hz.1,h₀],by linarith only [hz.2,h₁]⟩

end Chord.Packing.PackedRationalRectangle
