module

public import EH26.Batch69

/-! A finite answered schedule. Inputs run from the terminal pass to the
initial one, as in Chain65.build. The compiler retains the preceding
menu for the adjacent seed comparison. All passes share a label width,
an independence block and the same matrix of real parameters. -/

@[expose] public section
namespace EH26.Frame.Run70
open Trajectory Cert50 Cert64 Test69
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
set_option maxHeartbeats 4000000
set_option quotPrecheck false

abbrev Observations (B : Type) (a : Nat) :=
  List (List B × Term × Field.Sign × Truth67.Expr a)

structure Input (a : Nat) where
  step : Step
  oldCommon : List (Truth67.Expr a)
  oldLocal : List (List (Truth67.Expr a))
  common : List (Truth67.Expr a)
  column : List (List (Truth67.Expr a))
  optionCol : List (List (List (Truth67.Expr a)))
  optionQ : List (List (List (Truth67.Expr a)))
  observations : Observations Nat a

variable {a k d α : Nat} {A B : Type}

def Input.rows (v : Input a) (n : Nat) : Slots68.Rows n a where
  oldCommon := v.oldCommon
  oldLocal i := v.oldLocal[i.val]?.getD []
  common := v.common
  column i := v.column[i.val]?.getD []
  optionCol i j := (v.optionCol[i.val]?.getD [])[j.val]?.getD []
  optionQ i j := (v.optionQ[i.val]?.getD [])[j.val]?.getD []

def Input.obs (v : Input a) (z : Round A B) : Observations B a :=
  v.observations.map fun p => (p.1.map (fun i => z.new[i]?.getD z.dummy),p.2)

inductive Top (a : Nat) : Type → Type 1 where
  | start (T : Tests) : Top a Unit
  | answer {X Y : Type} {c : Nat} (prev : Chain X) (step : Step) (D : Syntax60.Cert X Y)
      (read : Fin c → Y) (write : Y → Fin c) (rows : Slots68.Rows c a)
      (os : Observations Y a) : Top a Y

def Top.chain : {Y : Type} → Top a Y → Chain Y
  | _, .start T => .start T
  | _, .answer q p D _ _ _ _ => .answer q p D

structure Output (α a : Nat) (Y : Type) where
  top : Top a Y
  parts : List (Batch69.Part α)

def edge [DecidableEq B] (l : Block k d) (u : Truth67.Menu B a) :
    {Y : Type} → [DecidableEq Y] → Top a Y → Syntax60.Cert Y B → Bool
  | _, _, .start _, C => Seed69.check C u
  | _, _, .answer _ _ D _ write rows os, C =>
    Seed69.checkRows C l u (Slots68.menu D write rows os) D.recipe (D.priorTests.map Prod.fst)

end EH26.Frame.Run70
