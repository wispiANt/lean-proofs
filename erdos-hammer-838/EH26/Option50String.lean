module

public import EH26.Option50Table

/-! The open interval up to the pivot slot contains the references
and all earlier active visits. At a fixed color it gives a single
dense string, with no endpoints, for both normalized tables. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Option50
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

variable (D : Ready P) (f : Map P.N.F K)

def past (i : Index) : Window :=
  ⟨D.V.J.a,(D.blocks.plan.slot i).a,Lean.Grind.Preorder.lt_trans D.blocks.plan.aIn.1 (D.blocks.plan.localSlot i).1⟩

namespace past
theorem incl {i x : Index} (m : (past D i).In x) : D.V.J.In x :=
  ⟨m.1,Lean.Grind.Preorder.lt_trans m.2 (Lean.Grind.Preorder.lt_trans (D.blocks.plan.slot i).lt
    (Lean.Grind.Preorder.lt_trans (D.blocks.plan.localSlot i).2 D.blocks.plan.aIn.2))⟩

theorem ref (i : Index) (b : B) : (past D i).In (D.blocks.plan.ref b) :=
  ⟨(Review49.front_ref D b).1,Shift.reference D i b⟩

theorem visit {i j : Index} (m : j < i) : (past D i).In (D.blocks.plan.visit j) :=
  ⟨(D.blocks.plan.alternative j _).1,Lean.Grind.Preorder.lt_trans (D.blocks.plan.room j).2 (D.blocks.plan.forward j i m)⟩

end past

abbrev String (i : Index) (a : B) := Seed48.Slice (data P.N.r) (past D i) a

theorem interior {i : Index} {a : B} (x : String D i a) :
    ∃ y z : String D i a, y < x ∧ x < z := by
  obtain ⟨y,ay,yx,hy⟩ := P.N.good.paint.1 _ _ x.property.1.1 a
  obtain ⟨z,xz,zb,hz⟩ := P.N.good.paint.1 _ _ x.property.1.2 a
  exact ⟨⟨y,⟨ay,Lean.Grind.Preorder.lt_trans yx x.property.1.2⟩,hy⟩,
    ⟨z,⟨Lean.Grind.Preorder.lt_trans x.property.1.1 xz,zb⟩,hz⟩,yx,xz⟩

variable (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K)
include ivK

theorem onString {i : Index} {a : B} (x : String D i a) :
    applyMat (writeC D f a) (coords D f a x.val) = P.layout.vector (rows P f) x.val ∧
    ∀ j, 0 < coords D f a x.val j := by
  have w := (normalized D f ivK).column _ (past.incl D x.property.1)
  have e : (rows P f).color x.val = a := x.property.2
  dsimp only at w
  rw [e] at w
  exact w

theorem growing (i : Index) (a : B) :
    Growth (fun x : String D i a => values (Natural.value K) (coords D f a x.val)) := by
  let u := fun x : String D i a => coords D f a x.val
  have pos (x : String D i a) (j : Fin (P.layout.dim a)) : 0 < u x j :=
    (onString D f ivK x).2 j
  apply Natural.frame_growth u pos
  intro x y xy r s rs
  apply Seed48.amplify (Seed48.dense (data P.N.r) (past D i) P.N.good.paint a)
    (fun z => u z r) (fun z => u z s) (fun z => pos z r) (fun z => pos z s) _ x y xy
  intro p q lt
  have e : (rows P f).color p.val = a := p.property.2
  have g := (normalized D f ivK).pair _ _ (past.incl D p.property.1)
    (past.incl D q.property.1) lt (e.trans q.property.2.symm)
  rw [e] at g
  exact g r s (by omega)

namespace Shift
variable {D f} {φ : Map P.N.F K} {i : Index} {b : B} (h : Shift D i b f φ)
include h

theorem action {a : B} (x : String D i a) :
    act (change D f φ a) (coords D f a x.val) = coords D φ a x.val := by
  have e := apply_compose (readD D φ a) (writeC D f a) (coords D f a x.val)
  rw [(onString D f ivK x).1,← h.before (Std.le_of_lt x.property.1.2)] at e
  exact e.symm

theorem string {a : B} (x : String D i a) :
    StringAt (Natural.value K) (change D f φ a) (coords D f a x.val) x
      (fun y => coords D f a y.val) := by
  refine ⟨Seed48.dense _ _ P.N.good.paint _,interior D x,rfl,
    fun y => (onString D f ivK y).2,?_,growing D f ivK i a,?_⟩
  · intro y
    rw [h.action ivK y]
    exact (onString D φ ivK y).2
  have e : (fun y : String D i a =>
      values (Natural.value K) (act (change D f φ a) (coords D f a y.val))) =
      (fun y : String D i a => values (Natural.value K) (coords D φ a y.val)) :=
    funext fun y => congrArg (values (Natural.value K)) (h.action ivK y)
  rw [e]
  exact growing D φ ivK i a

theorem protects {a : B} (x : String D i a) :
    Protects (Natural.value K) (change D f φ a)
      (values (Natural.value K) (coords D f a x.val)) := by
  let ref : String D i a := ⟨_,past.ref D i a,(D.blocks.plan.reference a).2⟩
  have unit : coords D f a ref.val = fun _ => 1 := (normalized D f ivK).unit a
  have u : coords D φ a ref.val = fun _ => 1 := (normalized D φ ivK).unit a
  have atRef := h.string ivK ref
  have norm := h.action ivK ref
  rw [unit] at atRef norm
  exact (h.string ivK x).protects _ atRef (norm.trans u)

end Shift

end EH26.Frame.Option50
