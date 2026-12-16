module

public import EK.ScalarData
public import EK.Frac

@[expose] public section


namespace EK.Large
namespace Scalar

@[simp] lemma val_add (k : ℚ) (p q : Scalar) :
    val k (p + q) = val k p + val k q := rfl

@[simp] lemma val_mul (k : ℚ) (p q : Scalar) :
    val k (p * q) = val k p * val k q := rfl

@[simp] lemma val_neg (k : ℚ) (p : Scalar) :
    val k (-p) = -val k p := by
  change (-1 : ℚ) * val k p = _
  rw [neg_one_mul]

@[simp] lemma val_sub (k : ℚ) (p q : Scalar) :
    val k (p - q) = val k p - val k q := by
  change val k (p + -q) = _
  rw [val_add, val_neg, sub_eq_add_neg]

@[simp] lemma val_ofNat (k : ℚ) (n : ℕ) :
    val k (no_index (OfNat.ofNat n)) = (n : ℚ) := rfl

theorem holds (x y z : ℝ) (k : ℕ) (q : Scalar) :
    Holds x y z ((k:ℝ)-64) q.pack (0,0,0) (q.val k : ℝ) := by
  induction q with
  | c a =>
    simpa only [pack, val, mul_one] using (Holds.one x y z ((k:ℝ)-64)).scale a
  | rank =>
    rw [pack, val]
    convert ((Holds.one x y z ((k:ℝ)-64)).scale 64).add (Holds.R x y z ((k:ℝ)-64)) using 1
    push_cast
    ring
  | plus p q hp hq =>
    rw [pack, val, Rat.cast_add]
    exact hp.add hq
  | times p q hp hq =>
    rw [pack, val, Rat.cast_mul]
    exact hp.mul hq
  | scale p a hp =>
    rw [pack, val, Rat.cast_mul]
    exact hp.scale a
  | divF p a hp =>
    cases a <;> rw [pack, val, Rat.cast_div] <;> convert hp.divF _ using 1 <;>
      simp only [Factor.val] <;> push_cast <;> ring

end Scalar

theorem Holds.scalar {k : ℕ} {x y z f : ℝ} {p : Frac} {d : Degree}
    (h : Holds x y z ((k:ℝ)-64) p d f) (hk : 64 ≤ k) (q : Scalar) :
    Holds x y z ((k:ℝ)-64) (q.pack * p) d ((q.val k : ℝ)*f) := by
  have t := (q.holds x y z k).mul h
  rw [show ((0,0,0) : Degree) + d = d from zero_add d] at t
  exact fun _ => t (sub_nonneg.mpr (by exact_mod_cast hk))

end EK.Large
