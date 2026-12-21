module

public import BM.Limit
public import EH26.FrameSymbols
public import EH26.FrameDominance
public import EH26.FrameProject

@[expose] public section

noncomputable section
namespace BM.Scale
open Std Lean.Grind EH26 EH26.Frame EH26.Frame.Linear EH26.Trajectory
open scoped Classical
variable {G : Type} [IntModule G] [LT G]

def delta (s : Sample G) (b : Row) (i j : Index) :=
  magnitude (dot b (s.x j) - dot b (s.x i))

def base (s : Sample G) (l r : Index) (b : Row) :=
  if Distance.Rising (delta s b) then dot b (s.x l) else dot b (s.x r)

def residual (s : Sample G) (l r : Index) (b : Row) (i : Index) :=
  dot b (s.x i) - base s l r b

def fixed (s : Sample G) (l r : Index) (t : Test) :=
  dot t.common s.y + (t.each.map (base s l r)).sum

end BM.Scale
