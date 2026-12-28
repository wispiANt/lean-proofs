module

public import Chord.PackedRationalRectangle

@[expose] public section

/-! The sign tests certify a rational error allowance or a bound on
the magnitude of an approximation on a compact rectangle. -/

namespace Chord.Packing.PackedRationalRectangle

open PackedPolynomialExpr

def subtract (p q : PackedRationalRectangle) : PackedRationalRectangle := p.add q.neg

theorem value_subtract (p q : PackedRationalRectangle) {X Y : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hp : 0 < p.denominator) (hq : 0 < q.denominator) :
    (p.subtract q).value X Y = p.value X Y-q.value X Y := by
  unfold subtract
  rw [value_add p q.neg hx hy hp hq,value_neg,sub_eq_add_neg]

def PackedSign (p : PackedRationalRectangle) (b : ℕ) : Prop :=
  let xy : Fin 2 → ℤ := ![2^(b+1),2^((b+1)*(p.polynomial.degree 0+1))]
  let N := evaluatePacked xy p.polynomial
  p.polynomial.bound < 2^b ∧ 0 ≤ N ∧
    N.toNat &&& fastDigitMask b ((p.polynomial.degree 0+1)*(p.polynomial.degree 1+1)) = 0

theorem PackedSign.nonneg {p : PackedRationalRectangle} {b : ℕ} (h : PackedSign p b)
    {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ p.value X Y := by
  unfold PackedSign at h
  simp only [evaluatePacked_eq] at h
  exact value_nonneg_of_certificate p b h.1 h.2.1 h.2.2 hx hy

theorem target_nonneg_of_error_and_packed_sign {p : PackedRationalRectangle} {b : ℕ}
    {ε M : ℚ} {X Y target : ℝ}
    (h : PackedSign (p.subtract (scalar ε)) b)
    (hp : 0 < p.denominator) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hError : RationalError 1 target (p.value X Y) M ε) : 0 ≤ target := by
  have he := h.nonneg hx hy
  rw [value_subtract _ _ hx hy hp ε.den_pos,value_scalar] at he
  have hBound := (abs_le.mp hError.error_bound).1
  linarith only [he,hBound]

end Chord.Packing.PackedRationalRectangle
