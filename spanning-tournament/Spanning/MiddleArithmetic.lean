module

public import Init

@[expose] public section
namespace Spanning

/-- The doubled surplus at reachable-set size r is a concave quadratic.
Choose a comparison endpoint according to its secant slope. -/
private theorem middle_surplus (k l n r : Int)
    (a : 4*l+1 ≤ k) (b : 2*(k+l)+1 ≤ n) (c : n+4*l+1 ≤ 4*k) (e : 0 ≤ l)
    (lo : 2*k-2*l ≤ r) (hi : r ≤ 2*k+2*l) :
    r*(2*(k+l)+1-r) ≤ 2*(n-r)*(2*k-(n-r)) := by
  have left : (2*k-2*l)*(4*l+1) ≤ 2*(n-2*k+2*l)*(2*k-(n-2*k+2*l)) := by
    -- With x = n-2k+2l the undoubled surplus factors as
    -- (x-2l-1)(2k-2l-1-x) + (k-3l-1).
    have := Int.mul_nonneg (show 0 ≤ n-2*k-1 by omega) (show 0 ≤ 4*k-4*l-1-n by omega)
    grind
  have right : 2*k+2*l ≤ 2*(n-2*k-2*l)*(2*k-(n-2*k-2*l)) := by
    have := Int.mul_nonneg (show 0 ≤ n-2*k-2*l-1 by omega) (show 0 ≤ 4*k-n+2*l-1 by omega)
    grind
  by_cases slope : r + (2*k-2*l) ≤ 4*n-6*k-2*l-1
  · have := Int.mul_nonneg (show 0 ≤ r-(2*k-2*l) by omega)
      (show 0 ≤ 4*n-6*k-2*l-1-r-(2*k-2*l) by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ 2*k+2*l-r by omega)
      (show 0 ≤ r+(2*k+2*l)-(4*n-6*k-2*l-1) by omega)
    grind

theorem extended_arithmetic {n k l r c : Nat} (pk : 4*l+1 ≤ k) (lo : 2*(k+l)+1 ≤ n) (hi : n+4*l+1 ≤ 4*k)
    (sum : r + c = n) (lower : 2*k ≤ r + 2*l) (upper : r ≤ 2*(k+l)) :
    2 * ((k+l) * r) + r + 2 * (c*c) ≤ r*r + 2*(2*k*c) := by
  have g := middle_surplus k l n r (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have sub : (n : Int) - r = c := by omega
  rw [sub] at g
  grind

theorem interval_arithmetic {n k l r c : Nat} (pk : 4*l+1 ≤ k) (lo : 2*(k+l)+1 ≤ n) (hi : n ≤ 3*k)
    (sum : r + c = n) (lower : 2*k ≤ r + 2*l) (upper : r ≤ 2*(k+l)) :
    2 * ((k+l) * r) + r + 2 * (c*c) ≤ r*r + 2*(2*k*c) :=
  extended_arithmetic pk lo (by omega) sum lower upper

theorem middle_arithmetic {n k r c : Nat} (hk : 8 ≤ k) (lo : 5*k ≤ 2*n) (hi : n ≤ 3*k)
    (sum : r + c = n) (lower : 2*k ≤ r + 2*((k-1)/4)) (upper : r ≤ 2*(k+(k-1)/4)) :
    2 * ((k+(k-1)/4) * r) + r + 2 * (c*c) ≤ r*r + 2*(2*k*c) :=
  interval_arithmetic (by omega) (by omega) hi sum lower upper

end Spanning
