module

public import EH26.Pass62
public import EH26.Symbols62

/-! The remaining report checks for a menu in physical coordinates. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Menu62
open Std Lean.Grind Linear Trajectory Cert50 Syntax60 Describe60 Symbols61 Pass62
open Sweep Sweep.Flags
open EH26.Sweep.Scalar.Field (Sign)

variable {A B I K J H L D : Type} {a r n : Nat}
  [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
  [DecidableEq K] [DecidableLT K] [DecidableEq D] [DecidableEq L]
  (C : Cert A B) (U : Ultra I) (hn : 0 < n) (old : Nat → A)
  (prefixData : WordData B (Formal Nat K))
  (m : Pivot57.Menu a r D L H) (t : Keys J L) (b : Blocks a J H) (β : Basis H K)
  (code : B → Fin a) (ss : (Nat → B) → List Sign)

local notation "M" => Formal Nat K
local notation "p" => Pass62.input C U hn old prefixData (fun _ _ _ => 0)
local notation "q" => Symbols62.input C U (p) m t b β code ss

def data : WordData B M := ⟨(q).entries,(q).marks⟩

def reportOf := fun f : Nat → B =>
  Slate.report (Value55.template (f ∘ (q).rank) (q).xs ((q).entries f) ((q).marks f))

end EH26.Frame.Menu62
