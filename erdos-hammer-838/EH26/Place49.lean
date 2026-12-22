module

public import EH26.Place49Auto
public import EH26.Place49Cells
public import EH26.Place49Column
public import EH26.Place49Normalize

/-! From unbounded winning through the first placement.
The parameter minimum is taken before choosing the working range.
The construction also records the actual initial matrix system. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Place49
open Std Trajectory Gap45 Min47 EH26.Sweep.Scalar.Field.Uni
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}

structure Placed (s : Schedule A) (l : Round A B) (c : Index → B) (v : Index → Tape F)
    (iv : P.IVT F) (J : Window) (deg : Nat) where
  m : Nat
  layout : Seed48.Layout B (width (.play s l) deg) m
  values : Fin m → F
  code : layout.terms = terms s l deg
  works : Seed48.Works (input s l c v) layout values J
  address : List Bool
  inside : ∀ ys, Increasing ys → J.On (ys.map (copy address))
  valid : Good (Seed48.program (input s l c v) address m (layout.tests l.new)) (Seed48.boxed values)
  N : Model B
  reach : Reach (Seed48.model (input s l c v) layout values iv address valid) N
  minimal : Minimal N
  size : N.vs.length ≤ m
  placement : ∀ W : Window, Nonempty (Arrangement N W)

theorem place (h : Profile (.play s l) T c v) (dense : Index.painted c)
    (iv : P.IVT F) (J : Window) (deg : Nat) : Nonempty (Placed s l c v iv J deg) := by
  obtain ⟨m,L,a,e,w,t,on',g,N,r,min,b,_⟩ := Seed48.frame (input s l c v) J (terms s l deg)
    (coherent h) (paint dense l.back) l.allB (unit s l deg) iv
  exact ⟨m,L,a,e,w,t,on',g,N,r,min,b,fun W => arrange N W min⟩

end EH26.Frame.Place49
