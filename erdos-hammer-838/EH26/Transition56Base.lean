module

public import EH26.Matrix54Span
public import EH26.Move55

/-! The mixed transition primitives at a general valuation.
Zero is totalized in syntax only. Positivity or the guard allows
the semantic conclusions to use the actual valuation. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Transition56
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48 Move55 Initial54 Matrix54
open scoped Classical
variable {K G : Type} [Lean.Grind.Field K] [LT K] [LE K]
  [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [Lean.Grind.IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  (ν : Valuation K G)

omit [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] [LawfulOrderLT G] [IsLinearOrder G] in
theorem sub_iff {g : Env Term} {e e' : Env K} (h : Subst.Realizes g e e')
    (u : Nat → G) (p : Valued.Formula) :
    (sub g p).holds ν e u ↔ p.holds ν e' u := by
  induction p generalizing e e' g u with
  | pure p => exact Subst.holds h p
  | cmp x y =>
    have z (a : Valued.Lin) : (subLin g a).eval ν e u = a.eval ν e' u := by
      induction a <;> simp_all only [subLin,Valued.Lin.eval,Subst.eval h]
    simp only [Move55.sub,Valued.Formula.holds,z]
  | neg _ ih => exact not_congr (ih h u)
  | both _ _ ih jh => exact and_congr (ih h u) (jh h u)
  | exF _ ih => exact exists_congr fun x => ih (Subst.extend_ok h (fun (_ _ : Fin 1) => x)) u
  | exG _ ih => exact exists_congr fun x => ih h (Valued.cons x u)

omit [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] [LawfulOrderLT G] [IsLinearOrder G] in
theorem all_iff (e : Env K) (u : Nat → G) (n : Nat) (p : Fin n → Valued.Formula) :
    (allRows n p).holds ν e u ↔ ∀ i, (p i).holds ν e u := by
  have aux (xs : List (Fin n)) :
      (xs.foldr (fun i a => Valued.Formula.both (p i) a) (.pure (.truth true))).holds ν e u ↔
        ∀ i ∈ xs, (p i).holds ν e u := by
    induction xs <;> simp_all [Valued.Formula.holds,Sentence.holds]
  rw [allRows,aux]; simp [List.finRange]

omit [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] [LawfulOrderLT G] [IsLinearOrder G] in
theorem quotient_iff (e : Env K) (u : Nat → G) (x y : Term) (p : Valued.Formula)
    (hy : y.eval (ops K) e ≠ 0) :
    (quotient x y p).holds ν e u ↔
      p.holds ν (Fiber.push ((y.eval (ops K) e)⁻¹ * x.eval (ops K) e) e) u := by
  have eq (t : K) : y.eval (ops K) e * t = x.eval (ops K) e ↔
      t = (y.eval (ops K) e)⁻¹ * x.eval (ops K) e := by
    constructor
    · intro h
      rw [← h,← Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.inv_mul_cancel hy,
        Lean.Grind.Semiring.one_mul]
    intro h
    rw [h,← Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.mul_inv_cancel hy,
      Lean.Grind.Semiring.one_mul]
  change (∃ t : K, y.up.eval (ops K) (Fiber.push t e) * t = x.up.eval (ops K) (Fiber.push t e) ∧
      p.holds ν (Fiber.push t e) u) ↔ _
  simp only [Fiber.push,Term.up_eval,eq,exists_eq_left]

omit [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] [LawfulOrderLT G] [IsLinearOrder G] in
theorem small_iff (e : Env K) (u : Nat → G) (i j : Nat) {n : Nat}
    (r s : Fin n) (t : K) :
    (small (decide (r=s)) i j).holds ν (Fiber.push t e) u ↔
      t - delta K r s ≠ 0 → ν.val (t - delta K r s) + u j < u i := by
  have h : (errTerm (decide (r=s))).eval (ops K) (Fiber.push t e) = t - delta K r s := by
    change t + (if decide (r=s) then Term.int (-1) else .int 0).eval _ _ = _
    by_cases a : r=s <;> simp [a,Term.eval,ops,delta] <;> grind
  simp only [Move55.small,Valued.Formula.holds,Valued.Lin.eval,Sentence.holds,h,Term.eval,
    Subst.zero,not_and,Classical.not_not]

  apply forall_congr'
  intro nz
  rw [Valued.value,if_neg nz]

omit [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem positive_iff [Lean.Grind.OrderedAdd G] (e : Env K) (u : Nat → G) (n : Nat) (t : K) :
    (positive n).holds ν (Fiber.push t e) u ↔ 0 < t ∧ ν.val t = u n := by
  rw [Move55.positive,Valued.Formula.holds,Valued.Formula.holds,Sentence.holds,Term.eval,Subst.zero]
  apply and_congr_right
  intro pos
  change 0 < t at pos
  simp only [matchQ,Valued.Formula.holds,Valued.Lin.eval,Sentence.holds]
  change ((¬ Valued.value ν t < u n) ∧ ¬ u n < Valued.value ν t) ∧ True ↔ _
  rw [Valued.value,if_neg (Lean.Grind.Preorder.ne_of_gt pos)]
  constructor
  · rintro ⟨⟨a,b⟩,_⟩; grind
  intro h
  simp [h,Lean.Grind.Preorder.lt_irrefl]

end EH26.Frame.Transition56
