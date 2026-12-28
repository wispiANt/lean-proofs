module

public import Chord.PackedRectangleSoundness

@[expose] public section

/-! Plain recursive evaluation for closed comparisons whose
expression is large enough to stall with the forcing recursors. -/

namespace Chord.Packing

def PackedPolynomialExpr.plainBound : PackedPolynomialExpr → ℕ
  | .scalar c => c.natAbs
  | .coordinate _ => 1
  | .add p q => p.plainBound+q.plainBound
  | .neg p => p.plainBound
  | .mul p q => (p.degree 0+q.degree 0+1)*(p.degree 1+q.degree 1+1)*p.plainBound*q.plainBound

theorem PackedPolynomialExpr.plainBound_eq (p : PackedPolynomialExpr) : p.plainBound = p.bound := by
  induction p <;> simp only [PackedPolynomialExpr.plainBound, PackedPolynomialExpr.bound,
    PackedPolynomialExpr.forceNat_eq, *]

namespace PackedRationalRectangle

theorem PackedSign.of_plain_checks {p : PackedRationalRectangle} {b : ℕ}
    (h : p.polynomial.plainBound < 2^b)
    (hs : let xy : Fin 2 → ℤ := ![2^(b+1),2^((b+1)*(p.polynomial.degree 0+1))]
      let N := p.polynomial.evaluate (RingHom.id ℤ) xy
      0 ≤ N ∧ N.toNat &&& fastDigitMask b ((p.polynomial.degree 0+1)*(p.polynomial.degree 1+1)) = 0) :
    PackedSign p b := by
  dsimp only [PackedSign]
  rw [← PackedPolynomialExpr.plainBound_eq, PackedPolynomialExpr.evaluatePacked_eq]
  exact ⟨h,hs⟩

end PackedRationalRectangle
end Chord.Packing
