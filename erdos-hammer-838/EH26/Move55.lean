module

public import EH26.Move55Column

/-! Two mixed atoms on the actual lifted tapes. The response row is
shared by all options. Each protection reads just the protected position. -/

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
local notation "K" => w.U.Power P.N.F
variable (ps : Polys P) (i : Index) (ys : List (w.U.Power P.N.F)) (len : ys.length = P.N.vs.length)
  (z : Fin l.width → (w.U.Power P.N.F)) (ys' : List (w.U.Power P.N.F)) (len' : ys'.length = P.N.vs.length)
  (u : Nat → Group (w.U.Power P.N.F)) (off : Nat)
local notation "M" => Sweep51.scheme w ps
include len len'

theorem optionTest_iff (b : B) (hu : ∀ r : Fin (P.layout.dim b), u (off+r.val) = (M).optionCol i b r)
    (hq : Initial54.atSlots u (off+P.layout.dim b) ((M).optionQ i b)) :
    (optionTest w ps b off).holds (Natural.value K)
      (binders (binders (binders (Profile50.physical D w.samples.positions (diagonal w.U) i)
        ys) (List.ofFn z)) ys') u ↔
    (M).cell (some i) ys' ∧ (M).readQ ys' = (M).optionQ i b ∧
      (M).column (Natural.value K) i b (extendZ z) ys' ((M).optionCol i b) := by
  let f := diagonal w.U (F:=P.N.F)
  let e := Profile50.physical D w.samples.positions f i
  let n := off+P.layout.dim b
  have eq : Initial54.atSlots u n (readQ D f ps ys') ↔ readQ D f ps ys' = (M).optionQ i b := by
    have size : (readQ D f ps ys').length = ((M).optionQ i b).length := by
      change _ = (qValues D ps (w.φ i b)).length
      simp [readQ,qValues,Option50.slots]
    constructor
    · intro h
      apply List.ext_getElem size
      intro j a k
      exact (h ⟨j,a⟩).trans (hq ⟨j,k⟩).symm
    intro h
    rw [h]
    exact hq
  have point : (Initial54.pointTest w ps false n).holds (Natural.value K)
      (binders e ys') u ↔ (M).cell (some i) ys' ∧ (M).readQ ys' = (M).optionQ i b := by
    have g := Initial54.pointBody_iff w ps false f w.ivK i ys' len'
    dsimp only [Initial54.setup,Bool.false_eq_true,if_false] at g
    simp only [Initial54.pointTest,Initial54.existsTuple_iff,e,g]
    change _ ↔ region D f (some i) ys' ∧ readQ D f ps ys' = (M).optionQ i b
    rw [← eq]
    simp
  rw [optionTest,Valued.Formula.holds,sub_iff (takeOut_ok ys e z ys' len' len),point,and_assoc]
  apply and_congr_right
  intro cell
  exact and_congr Iff.rfl (col_iff w f i ys len z ys' len' u off w.ivK b ((M).optionCol i b)
    hu (Chart50.region_frame D f w.ivK cell))

theorem safeTest_iff (hu : ∀ r : Fin ((M).dim ((M).color i)), u (off+r.val) = (M).u i r)
    (hy : (M).frame ys) (hy' : (M).frame ys') :
    (safeTest w ((M).color i) off).holds (Natural.value K)
      (binders (binders (binders (Profile50.physical D w.samples.positions (diagonal w.U) i)
        ys) (List.ofFn z)) ys') u ↔
    Protects (Natural.value K) ((M).change ((M).color i) ys ys') ((M).u i) :=
  safe_iff w (diagonal w.U) i ys len z ys' len' u off ((M).color i) ((M).u i) hu hy hy'

end EH26.Frame.Move55
