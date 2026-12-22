module

public import EH26.Fixed67Compile
public import EH26.Support75Safe

@[expose] public section
set_option maxHeartbeats 2000000
set_option Elab.async false
namespace EH26.Frame.FrameCode76
open Trajectory Cert50 Linear Place49 Lead52 Cert64
open Sweep.Scalar Sweep.Scalar.Field.Uni

/-! ### The intended data -/
variable {A B : Type}

/-- One matrix pair per color, a formula for every address and the
positions of the reference entries in the W row. -/
structure Frame (s : Schedule A) (l : Round A B) (T : Tests) where
  size : Nat
  layout : Seed48.Layout B (width (.play s l) (Table65.bound T)) size
  rows : ∀ b, 0 < layout.dim b
  code : layout.terms = Place49.terms s l (Table65.bound T)
  name : Fin size → Sentence
  params : Nat
  ref : B → Bool → Nat → Nat

/-! ### The frames -/
noncomputable section
open Std Gap45 Min47 Cell48 Cells Sweep49 Natural Option50 Sweep50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable [DecidableEq B] {F : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : Tests} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {P : Placed s l c v iv J (Table65.bound T)}

/-- The constant monomial forces at least one row in every frame. -/
theorem dim_pos (D : Ready P) (b : B) : 0 < P.layout.dim b := by
  apply Nat.pos_of_ne_zero
  intro e
  obtain ⟨j,hj⟩ := Place49.unit s l (Table65.bound T)
  have ref := D.blocks.plan.reference b
  have h := (D.normalized.2.column (D.blocks.plan.ref b) (D.blocks.plan.rIn.incl ref.1)).1
  have co : (data P.N.r).color (D.blocks.plan.ref b) = b := ref.2
  rw [co] at h
  have z : List.finRange (P.layout.dim b) = [] :=
    List.length_eq_zero_iff.mp (List.length_finRange.trans e)
  have eq := congrFun h j
  simp only [applyMat,z,total_nil,Seed48.Layout.vector,P.code,hj,Term.eval,ops,
    Lean.Grind.Ring.intCast_one] at eq
  exact (show (0:P.N.F) ≠ 1 from Lean.Grind.Field.zero_ne_one) eq

variable {D : Ready P} (w : Witnesses D)

/-- Each entry of a reference sample has a place inside the W row. A
missing place would read as zero, so existence alone does not bound it. -/
theorem inside (b : B) (z : Bool) (k : Nat)
    (r : k < Profile50.width (cells s).length l.width z) :
    ∃ j, j < (Profile50.codes D w.samples.positions).length ∧
      Profile50.allowed none (Profile50.codes D w.samples.positions)[j]? ∧
      ∀ i, Profile50.word D (Profile50.codes D w.samples.positions) i 0 j =
        Profile50.atRow (P:=P) (D.blocks.plan.ref b) z k := by
  have left : D.blocks.plan.ref b ∈ Profile50.left D w.samples.positions :=
    Profile50.tidy_mem.mpr (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨b,P.N.good.full b,rfl⟩)))
  have m : Profile50.Code.left (D.blocks.plan.ref b) z k ∈
      Profile50.codes D w.samples.positions :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_,left,Profile50.row_mem _ _ _ _ _ r⟩))))
  obtain ⟨j,t⟩ := List.getElem?_of_mem m
  refine ⟨j,(List.getElem?_eq_some_iff.mp t).1,by rw [t]; trivial,fun i => ?_⟩
  simp [Profile50.word,push,t,Profile50.entry]

open scoped Classical in
def site (b : B) (z : Bool) (k : Nat) : Nat :=
  if r : k < Profile50.width (cells s).length l.width z then (inside w b z k r).choose
  else (w.auxiliary.ref b z k).choose

/-- The frame data of a placed answer sweep. The formulas read the W
row, and `ref` gives the places of the reference sample there. -/
def actual : Frame s l T where
  size := P.m
  layout := P.layout
  rows := dim_pos D
  code := P.code
  name := w.auxiliary.matrix
  params := P.N.vs.length
  ref := site w

end

end EH26.Frame.FrameCode76
