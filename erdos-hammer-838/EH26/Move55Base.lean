module

public import EH26.Initial54Point

/-! Substitution, field quotients, positivity and guarded strict comparison. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move55
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K]
  [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]

def extendZ {n : Nat} (z : Fin n → K) (k : Nat) := if h : k < n then z ⟨k,h⟩ else 0
open Initial54
def subLin (g : Env Term) : Valued.Lin → Valued.Lin
  | .val x => .val (Subst.term g x)
  | .plus x y => .plus (subLin g x) (subLin g y)
  | .scale n x => .scale n (subLin g x)
  | x => x

def sub (g : Env Term) : Valued.Formula → Valued.Formula
  | .pure p => .pure (Subst.apply g p)
  | .cmp x y => .cmp (subLin g x) (subLin g y)
  | .both x y => .both (sub g x) (sub g y)
  | .neg x => .neg (sub g x)
  | .exF x => .exF (sub (Subst.lift g) x)
  | .exG x => .exG (sub g x)

local notation "ν" => Natural.value K
theorem sub_iff {g : Env Term} {e e' : Env K} (h : Subst.Realizes g e e')
    (u : Nat → Group K) (p : Valued.Formula) :
    (sub g p).holds ν e u ↔ p.holds ν e' u := by
  induction p generalizing e e' g u with
  | pure p => exact Subst.holds h p
  | cmp x y =>
    have z (a : Valued.Lin) : (subLin g a).eval ν e u = a.eval ν e' u := by
      induction a <;> simp_all only [subLin,Valued.Lin.eval,Subst.eval h]
    simp only [sub,Valued.Formula.holds,z]
  | neg _ ih => exact not_congr (ih h u)
  | both _ _ ih jh => exact and_congr (ih h u) (jh h u)
  | exF _ ih => exact exists_congr fun x => ih (Subst.extend_ok h (fun (_ _ : Fin 1) => x)) u
  | exG _ ih => exact exists_congr fun x => ih h (Valued.cons x u)

def allRows (n : Nat) (p : Fin n → Valued.Formula) :=
  (List.finRange n).foldr (fun i a => Valued.Formula.both (p i) a) (.pure (.truth true))

theorem all_iff (e : Env K) (u : Nat → Group K) (n : Nat) (p : Fin n → Valued.Formula) :
    (allRows n p).holds ν e u ↔ ∀ i, (p i).holds ν e u := by
  have aux (xs : List (Fin n)) :
      (xs.foldr (fun i a => Valued.Formula.both (p i) a) (.pure (.truth true))).holds ν e u ↔
        ∀ i ∈ xs, (p i).holds ν e u := by
    induction xs <;> simp_all [Valued.Formula.holds,Sentence.holds]
  rw [allRows,aux]; simp [List.finRange]

def quotient (x y : Term) (p : Valued.Formula) : Valued.Formula :=
  .exF (.both (.pure (.equal (.mul y.up (.var 0 0 0)) x.up)) p)

theorem quotient_iff (e : Env K) (u : Nat → Group K) (x y : Term) (p : Valued.Formula)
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

def positive (n : Nat) : Valued.Formula :=
  .both (.pure (.less (.int 0) (.var 0 0 0))) (matchQ [.var 0 0 0] n)

theorem positive_iff (e : Env K) (u : Nat → Group K) (n : Nat) (t : K) :
    (positive n).holds ν (Fiber.push t e) u ↔ 0 < t ∧ val t = u n := by
  rw [positive,Valued.Formula.holds,Valued.Formula.holds,Sentence.holds,Term.eval,Subst.zero]
  rw [matchQ_iff]
  exact and_congr Iff.rfl ⟨fun h => h ⟨0,by simp [valuesOf]⟩, fun h i => by
    obtain ⟨i,hi⟩ := i
    simp [valuesOf] at hi
    obtain rfl : i = 0 := by omega
    exact h⟩


def errTerm (same : Bool) :=
  Term.add (.var 0 0 0) (if same then .int (-1) else .int 0)

def small (same : Bool) (i j : Nat) : Valued.Formula :=
  let t := errTerm same
  .neg (.both (.neg (.pure (.equal t (.int 0))))
    (.neg (.cmp (.plus (.val t) (.var j)) (.var i))))

theorem small_iff (e : Env K) (u : Nat → Group K) (i j : Nat) {n : Nat}
    (r s : Fin n) (t : K) :
    (small (decide (r=s)) i j).holds ν (Fiber.push t e) u ↔
      t - delta K r s ≠ 0 → val (t - delta K r s) + u j < u i := by
  have h : (errTerm (decide (r=s))).eval (ops K) (Fiber.push t e) = t - delta K r s := by
    change t + (if decide (r=s) then Term.int (-1) else .int 0).eval _ _ = _
    by_cases a : r=s <;> simp [a,Term.eval,ops,delta] <;> grind
  simp only [small,Valued.Formula.holds,Valued.Lin.eval,Sentence.holds,h,Term.eval,
    Subst.zero,Local51.natural_lookup,not_and,Classical.not_not]

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem skip_ok (e : Env K) (xs : List K) {k : Nat} (len : xs.length = k) :
    Subst.Realizes (skipN k) (binders e xs) e := len ▸ shifted e xs

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem raised_ok (xs : List K) {k : Nat} (len : xs.length = k)
    {e e' : Env K} {g : Env Term} (h : Subst.Realizes g e e') :
    Subst.Realizes (raise g k) (binders e xs) (binders e' xs) := len ▸ raised h xs

end EH26.Frame.Move55
