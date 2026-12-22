module

public import EH26.Tensor52

/-! The raw tape in the minimized field and its word coordinates. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Lead52
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder (lt_trans)
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  (D : Ready P) {n : Nat} (b : Fin n → B)

def tape (P : Placed s l c v iv J deg) (i : Index) : Tape P.N.F :=
  Trajectory.push (P.N.r.Z i) (Profile50.restore s (P.N.r.X i))

theorem raw (P : Placed s l c v iv J deg) (typed : ∀ x, Typed (.play s l) (v x))
    (i : Index) : Typed (.play s l) (tape P i) ∧ flat s (tape P i) = P.N.r.X i := by
  obtain ⟨j,t,_,hx,hz,_⟩ := Review49.Placed.source P
  let x := direction l.back (copy t i)
  have e : tape P i = Profile50.send j (v x) := by
    funext d k
    cases d with
    | zero => exact hz _ _
    | succ d =>
      change Profile50.restore s (P.N.r.X i) d k = _
      rw [funext (hx i)]
      exact congrFun (congrFun (Profile50.restore_ok j s (v x) (typed x).1) d) k
  rw [e]
  refine ⟨Profile50.mapped_typed j _ (typed x),?_⟩
  funext k
  rw [hx]
  change flat s (Profile50.send j (v x)) k = j.map (flat s (v x) k)
  unfold flat
  split
  · rfl
  · exact (Review49.map_zero j).symm

def tapes (x : Pick D b) (r : Fin n) := tape P (x.site r)

end EH26.Frame.Lead52
