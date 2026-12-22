module

public import EH26.Option50Shift

/-! The entire transported table works on its own transported profile.
For an option its names and normalization factors can equally be read
using the original base data and original reference columns. -/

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

def readD (b : B) :=
  divideRows (divisors (rows P f) P.layout (table D f) D.blocks.plan.ref b)
    (P.layout.readD b (table D f))

def writeC (b : B) :=
  scaleCols (divisors (rows P f) P.layout (table D f) D.blocks.plan.ref b)
    (P.layout.readB b (table D f))

def coords (b : B) (x : Index) :=
  applyMat (readD D f b) (P.layout.vector (rows P f) x)

def change (φ : Map P.N.F K) (b : B) :=
  EH26.Frame.compose (readD D φ b) (writeC D f b)

variable (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K)
include ivK

theorem embedded (W : Window) :
    Seed48.Works (rows P f) P.layout (table D f) W := by
  obtain ⟨_,z,_,lt,_⟩ := P.N.good.paint.2 W.b l.dummy
  let E : Window := ⟨W.b,z,lt⟩
  have same : TableType P.N E f D.a (table D f) := by
    intro is _ q
    have a := f.holds_iff (env P.N.r (List.ofFn D.a) is)
      (EH26.Sweep.Scalar.Field.Uni.P.library P.N.iv).laws (EH26.Sweep.Scalar.Field.Uni.P.library ivK).laws q
    have eq : (List.ofFn D.a).map f.map = List.ofFn (table D f) := by
      apply List.ext_getElem <;> simp [table]
    rw [map_env,eq] at a
    exact a.symm
  exact same.works f (Std.le_refl W.b) (D.works W)

theorem normalized :
    Normalized (rows P f) P.layout D.V.J D.blocks.plan.ref (readD D f) (writeC D f) :=
  (normalize D.blocks.plan (embedded D f ivK D.V.J)).2

theorem named : ∀ j,
    Fiber.Unique (D.θ j) (env (transport f P.N.r []) (point P f) []) (table D f j) := by
  intro j
  have a := (map_test P.N.iv ivK f (env P.N.r P.N.vs []) [D.a j] (Fiber.uniqueTest (D.θ j))).mpr
    ((Fiber.unique_ok _ _ _).mpr (D.unique j))
  rw [map_env] at a
  exact (Fiber.unique_ok _ _ _).mp a

namespace Shift
variable {D f} {φ : Map P.N.F K} {i : Index} {b : B} (h : Shift D i b f φ)
include h

theorem named : ∀ j,
    Fiber.Unique (D.θ j) (env (transport f P.N.r []) (point P φ) []) (table D φ j) := by
  have e : env (transport f P.N.r []) (point P φ) [] =
      env (transport φ P.N.r []) (point P φ) [] := by
    funext d i j
    match d with
    | 0 | 1 | 2 | _+4 => rfl
    | 3 => exact (h.base i j).symm
  rw [e]
  exact Option50.named D φ ivK

omit ivK [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem factors (a : B) :
    divisors (rows P φ) P.layout (table D φ) D.blocks.plan.ref a =
    divisors (rows P f) P.layout (table D φ) D.blocks.plan.ref a := by
  unfold divisors
  rw [h.before (Std.le_of_lt (reference D i a))]

theorem column :
    let v := P.layout.vector (rows P f) (D.blocks.plan.visit i)
    applyMat (writeC D φ b) (applyMat (readD D φ b) v) = v ∧
      ∀ j, 0 < applyMat (readD D φ b) v j := by
  have a := (normalized D φ ivK).column _ (D.blocks.plan.alternative i b)
  have e : (rows P φ).color (D.blocks.plan.alt i b) = b := (D.blocks.plan.choice i b).2
  dsimp only at a
  rw [e,h.pivot] at a
  exact a

end Shift

end EH26.Frame.Option50
