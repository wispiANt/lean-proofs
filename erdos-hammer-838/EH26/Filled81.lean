module

public import EH26.Finite75
public import EH26.Linked75
public import EH26.Mixed81
public import EH26.Race76

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Filled81
open Std Lean.Grind Linear Trajectory Describe60 Original74 Array74 Joint55 Free80
open Sweep.Scalar Sweep.Scalar.Field.Uni
open R.Enum (Block basis)
open Truth67 (Expr Menu column)
open Order69 (Label)
open Column67 (eval eval_sum eval_scale eval_zero eval_spike)
open scoped Classical

variable {G C J : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] [DecidableEq C] {a : Nat}
  {o : Sweep.Pivot.OrderTable (Label a)} {k d : Nat} {l : Block k d}
  {x : Matrix R k d} {h : R.Enum.Independent x l} {c : Index → C}
  {S : J → Side G} {m : J → Menu C a}

/-! ### Observations carried by a source of the chart -/

/-- An observation which carries the value of a source is a fraction of one
row of that source's menu at the observation's positions. -/
theorem carried {B : Type} (σ : Src C a) (f : Sweep.Scalar.Term → Sweep.Scalar.Term) (up : B → C) (os : Run70.Observations B a)
    (car : Carries o l x h σ f up os) {q : List B × Sweep.Scalar.Term × Sweep.Scalar.Field.Sign × Expr a} (hq : q ∈ os)
    (N : Nat) (ρ : Fin N → C) (is : List (Fin N)) (s : is.Pairwise (· < ·))
    (len : is.length = q.1.length) (col : is.map ρ = q.1.map up) :
    (((σ.graph (q.1.map up) (f q.2.1)).2.1+1 : Nat) : Int) •
        Truth70.eval o l x h N (is.map Fin.val) q.2.2.2 =
      Linear.dot (σ.graph (q.1.map up) (f q.2.1)).2.2 (formal o l x h σ.menu N ρ is) := by
  rw [(car q hq).2 N is s len]
  have := Records74.value σ.menu id o l x h σ.fixed σ.own id σ.graph (q.1.map up) (f q.2.1) N ρ is
    (by rw [List.map_id,col])
  rw [List.map_id] at this
  exact this

end EH26.Frame.Filled81
