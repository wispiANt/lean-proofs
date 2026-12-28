module

public import Joined.Recover.LocalWidths

@[expose] public section

namespace Window.Recover

/-- Exact left-prefix identity (10.4). The centered count uses the actual
rank of the row in the left part. -/
theorem prefix_drift_left (a : Parameters) (X : Row a.n) (J v : ℕ)
    (hr : 0 < a.r) (hm : 0 < width a J) :
    let m := (width a J : ℝ)
    let l := ((prefixCount (width a J) X : ℕ) : ℝ) - J
    let H := (prefixCount v X : ℝ) -
      (prefixCount (width a J) X : ℝ) * v / m
    centeredAtWidth a X v =
      l * v / m + (Split.pure a J).α * (m - v) / a.r + H := by
  dsimp only
  have hr' : (a.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hm' : (width a J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hwidth : (width a J : ℝ) = (a.t : ℝ) + a.r * J := by
    simp [width]
  unfold centeredAtWidth Split.α Split.a Split.pure
  field_simp
  rw [hwidth]
  ring

/-- Exact right-prefix identity (10.4). The conditional mean is computed
with the remaining row size and the actual outside population. -/
theorem prefix_drift_right (a : Parameters) (X : Row a.n) (J v : ℕ)
    (hr : 0 < a.r) (hm : width a J < a.n) (hj : J ≤ a.d) :
    let m := (width a J : ℝ)
    let N := ((a.n - width a J : ℕ) : ℝ)
    let l := ((prefixCount (width a J) X : ℕ) : ℝ) - J
    let H := (prefixCount v X : ℝ) - prefixCount (width a J) X -
      ((a.d : ℝ) - prefixCount (width a J) X) * (v - m) / N
    centeredAtWidth a X v =
      l * (1 - (v - m) / N) + (Split.pure a J).β * (v - m) / a.r + H := by
  dsimp only
  have hr' : (a.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hN' : ((a.n - width a J : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwidth : (width a J : ℝ) = (a.t : ℝ) + a.r * J := by
    simp [width]
  unfold centeredAtWidth Split.β Split.e Split.g Split.N Split.pure
  rw [Nat.cast_sub hj]
  field_simp
  rw [hwidth]
  ring

end Window.Recover
