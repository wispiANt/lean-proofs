module

public import EH26.ValuedLead

/-! Eliminate one cofinal fiber quantifier even from mixed tests. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Trajectory Test
variable {A : Type}

def rewriteLin (g : Lin) : Lin → Test Lin
  | .zero => .leaf .zero
  | .var i => .leaf (.var i)
  | .val a => (observe g a).bind fun r => .leaf r.2
  | .plus a b => (rewriteLin g a).bind fun x =>
      (rewriteLin g b).bind fun y => .leaf (.plus x y)
  | .scale n a => (rewriteLin g a).bind fun x => .leaf (.scale n x)

def cofinal (g : Lin) : Test A → Test A
  | .leaf a => .leaf a
  | .ask a f => (observe g a).bind fun r => cofinal g (f r.1)
  | .lt l y n => (rewriteLin g l).bind fun x => .lt x (cofinal g y) (cofinal g n)

variable (v : Valuation F G) (o : Onto v) (e : Env F) (u : Nat → G)
include o

theorem rewriteLin_eq (g l : Lin) :
    Late v (g.eval v e u) fun x =>
      l.eval v (adj e x) u = (run v e u (rewriteLin g l)).eval v e u := by
  induction l with
  | zero | var => exact .all o fun _ _ => rfl
  | val a =>
    rw [rewriteLin,bind_eq]
    exact (observe_correct v o e u g a).mono fun _ _ k => k.2
  | plus _ _ ha hb =>
    rw [rewriteLin,bind_eq,bind_eq,run]
    exact (ha.and hb).mono fun x _ h => by rw [Lin.eval,Lin.eval,h.1,h.2]
  | scale _ _ h =>
    rw [rewriteLin,bind_eq,run]
    exact h.mono fun x _ k => by rw [Lin.eval,Lin.eval,k]

theorem cofinal_eq (g : Lin) (p : Test A) :
    Late v (g.eval v e u) fun x => run v (adj e x) u p = run v e u (cofinal g p) := by
  induction p with
  | leaf => exact .all o fun _ _ => rfl
  | ask a f ih =>
    rw [cofinal,bind_eq]
    apply ((observe_correct v o e u g a).and (ih (run v e u (observe g a)).1)).mono
    rintro x _ ⟨⟨s,_⟩,k⟩
    rw [run,s,k]
  | lt l y n hy hn =>
    rw [cofinal,bind_eq,run]
    apply ((rewriteLin_eq v o e u g l).and (hy.and hn)).mono
    rintro x _ ⟨t,r,d⟩
    rw [run,t,r,d]

theorem cofinal_iff (g : Lin) (p : Test Bool) :
    run v e u (cofinal g p) = true ↔
    Late v (g.eval v e u) (fun x => run v (adj e x) u p = true) := by
  rw [← Late.const o (g.eval v e u) (run v e u (cofinal g p) = true)]
  exact Late.iff ((cofinal_eq v o e u g p).mono fun _ _ k => by rw [k])

end EH26.Valued
