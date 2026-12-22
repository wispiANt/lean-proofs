module

public import EH26.RegisterBound
public import EH26.RegisterEdge
public import EH26.RegisterPrune
public import EH26.RegisterTilt

/-! Direct edge estimate in the reweighted tree. A split child on
the earlier side with a surviving descendant has paid only the
reciprocal of its current register posterior. This avoids the full
marked-history comparison for the edge test. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Process
open Extract (price eta)
variable {X : Type} {k d : Nat}

namespace Pruning
variable (p : Pruning X)

theorem retained_mass {T : Law X} (ht : Occurs (compile p.fresh p.xs p.pos).trees T)
    {x : X} {w : Rat} (hx : (x,w) ∈ T.atoms) (ok : p.erase x = false) : p.ρ ≤ w := by
  rw [(leaf _ _ _ ht hx).2]
  apply Rat.not_lt.mp
  intro e
  simp [erase,newSmall,e] at ok

end Pruning

namespace Trace
variable (a : Trace X) (p : Pruning X) (F : Band.Frame k d)

open Classical in
noncomputable def failure (T : Law X) : Bool :=
  decide (∃ x, Occurs T x ∧ ∃ y, Occurs T y ∧ a.deficit F x y)

theorem safe {T : Law X} (ok : a.failure F T = false)
    {x y : X} (hx : Occurs T x) (hy : Occurs T y)
    (gx : a.good x) (gy : a.good y) (e : (a.label x).x < (a.label y).x) :
    (price k (a.stage x y) - eta k)*d ≤ (F.gap (a.label x) (a.label y):Rat) := by
  apply Rat.not_lt.mp
  intro v
  classical
  have z : a.failure F T = true := decide_eq_true ⟨x,hx,y,hy,gx,gy,e,v⟩
  rw [ok] at z
  contradiction

end Trace
end EH26.Registers
