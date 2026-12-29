module

public import GeneralPosition.Scalar
public import GeneralPosition.Statements

@[expose] public section

namespace Cascade.Scalar

private theorem quadratic {A B C l r z : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ B)
    (hz : l ≤ z) (hr : z ≤ r)
    (left : 0 ≤ A*l*l-B*l+C) (right : 0 ≤ A*r*r-B*r+C)
    (cases : A ≤ 0 ∨ B ≤ 2*A*l ∨ 2*A*r ≤ B ∨ B*B ≤ 4*A*C) :
    0 ≤ A*z*z-B*z+C := by
  by_cases ha : A ≤ 0
  · have h := mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ B-A*(r+z) from sub_nonneg.mpr
        ((mul_nonpos_of_nonpos_of_nonneg ha (by linarith)).trans hb))
    linarith
  have hp : 0 < A := lt_of_not_ge ha
  rcases cases with h | h | h | h
  · contradiction
  · have hx := mul_nonneg (sub_nonneg.mpr hz)
      (show 0 ≤ A*(z+l)-B by nlinarith)
    linarith
  · have hx := mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ B-A*(r+z) by nlinarith)
    linarith
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 4*A by positivity)
    linarith [sq_nonneg (2*A*z-B)]

/-- Endpoint and vertex tests certify the entire real interval. -/
theorem positive_sound {U V B C l r : ℕ} (h : positive U V B C l r = true)
    {z : ℝ} (hz : (l : ℝ) ≤ z) (hr : z ≤ r) :
    (V : ℝ)*z*z+B*z ≤ (U : ℝ)*z*z+C := by
  simp only [positive, decide_eq_true_eq] at h
  obtain ⟨left, right, cases⟩ := h
  have hl : (V : ℝ)*l*l+B*l ≤ (U : ℝ)*l*l+C := by exact_mod_cast left
  have hu : (V : ℝ)*r*r+B*r ≤ (U : ℝ)*r*r+C := by exact_mod_cast right
  suffices 0 ≤ ((U : ℝ)-V)*z*z-B*z+C by linarith
  apply quadratic (l := l) (r := r) (by positivity) (by positivity) hz hr
    (by linarith) (by linarith)
  by_cases hle : U ≤ V
  · exact Or.inl (sub_nonpos.mpr (by exact_mod_cast hle))
  have he : (↑(U-V) : ℝ) = (U : ℝ)-V := Nat.cast_sub (by omega)
  rw [← he]
  exact Or.inr (by exact_mod_cast cases.resolve_left hle)

/-- In units z = S x. Either the simultaneous price suffices,
or the child estimate is available and suffices with the rounded loss. -/
theorem depth_sound {a q n h Z F G i start R : ℕ}
    (test : depth a q n h Z F G i start R = true)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ Z) :
    let S := scale
    let y := max (i+1) (n-h*(i+1))
    let u := (h+1)*(i+1)
    let loss := (h+1)*S+(u-1)*R
    (↑(F*F) : ℝ)*z*z ≤ ↑(i*(i+1)*(y-i)*S^4 : ℕ) ∨
      ((0 < G ∧ u*q ≤ a ∧ u+q ≤ a ∧ q*S*S ≤ i*R*R) ∧
      (↑(F*F) : ℝ)*z*z+↑(i*G*loss*S : ℕ)*z ≤ (↑(S*G) : ℝ)*z*z+↑(i*y*S^4 : ℕ)) := by
  intro S y u loss
  simp only [depth, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at test
  obtain ⟨bound, alt⟩ := test
  rcases le_or_gt z (start : ℝ) with hs | hs
  · left
    calc
      _ ≤ (↑(F*F) : ℝ)*start*start :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hs hz (by positivity)
      _ = ↑(start*start*F*F) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.mpr bound
  · right
    rcases alt with small | ⟨ok, pos⟩
    · exact (hs.not_ge (hz'.trans (Nat.cast_le.mpr small))).elim
    exact ⟨ok, positive_sound pos hs.le hz'⟩

end Cascade.Scalar
