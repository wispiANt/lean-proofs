module

public import Chord.BoxSoundness
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A common-denominator identity for rectangle certificates. Clearing
denominators term by term keeps the expansion proof independent of the
Taylor polynomial's total degree. -/

namespace Chord.Packing

structure RectangleTerm where
  coefficient : ℚ
  xDegree : ℕ
  yDegree : ℕ
  deriving DecidableEq

noncomputable def evaluateTerms (terms : List RectangleTerm) (x y : ℝ) : ℝ :=
  (terms.map fun t => (t.coefficient : ℝ)*x^t.xDegree*y^t.yDegree).sum

noncomputable def homogeneousTerms (terms : List RectangleTerm) (dx dy : ℕ)
    (u v U V : ℝ) : ℝ :=
  (terms.map fun t => (t.coefficient : ℝ)*u^t.xDegree*v^t.yDegree*
    U^(dx-t.xDegree)*V^(dy-t.yDegree)).sum

theorem homogeneousTerms_eq (terms : List RectangleTerm) (dx dy : ℕ) (u v U V : ℝ)
    (hU : U ≠ 0) (hV : V ≠ 0)
    (hdegree : ∀ t ∈ terms, t.xDegree ≤ dx ∧ t.yDegree ≤ dy) :
    homogeneousTerms terms dx dy u v U V = U^dx*V^dy*evaluateTerms terms (u/U) (v/V) := by
  induction terms with
  | nil => simp [homogeneousTerms,evaluateTerms]
  | cons t ts ih =>
    have hx := (hdegree t List.mem_cons_self).1
    have hy := (hdegree t List.mem_cons_self).2
    have ih' := ih (fun s hs => hdegree s (List.mem_cons_of_mem _ hs))
    simp only [homogeneousTerms,List.map_cons,List.sum_cons]
    change (t.coefficient : ℝ)*u^t.xDegree*v^t.yDegree*U^(dx-t.xDegree)*V^(dy-t.yDegree) +
        homogeneousTerms ts dx dy u v U V =
      U^dx*V^dy*((t.coefficient : ℝ)*(u/U)^t.xDegree*(v/V)^t.yDegree +
        evaluateTerms ts (u/U) (v/V))
    rw [ih',mul_add]
    apply congrArg₂ (· + ·) _ rfl
    rw [div_pow,div_pow]
    conv_rhs =>
      rw [show dx = dx-t.xDegree+t.xDegree by omega, show dy = dy-t.yDegree+t.yDegree by omega,
        pow_add,pow_add]
    field_simp [hU,hV]

end Chord.Packing
