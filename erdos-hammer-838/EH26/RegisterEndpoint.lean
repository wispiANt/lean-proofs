module

public import EH26.RegisterDirect

/-! Paying for the three conditioning events, followed by
the connection to the retained drawing. -/

@[expose] public section
namespace EH26.Registers.Trace
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo
open Geo.Words.Game.Marker
variable {X : Type} {k d : Nat} (a : Trace X)

variable (F : Band.Frame k d)

theorem drawing {T : Law X} {i : Nat} {c : Copy} {D : Drawing}
    (ok : a.failure F T = false) (support : D.Support c)
    (rep : Nat → X) (chosen : ∀ x, x ≤ c.code.last → Occurs T (rep x))
    (good : ∀ x, x ≤ c.code.last → a.good (rep x))
    (points : ∀ x, x ≤ c.code.last → a.label (rep x) = D.point x)
    (mem : ∀ x, x ≤ c.code.last → D.point x ∈ F.pts)
    (pair : ∀ x y, x < y → y ≤ c.code.last → F.edge (D.point x) (D.point y) = i)
    (time : ∀ x y, x < y → y ≤ c.code.last → a.stage (rep x) (rep y) = c.code.edge x y) :
    F.Drawn i c D := by
  refine ⟨support,mem,pair,?_⟩
  intro x y xy hy
  have hx : x ≤ c.code.last := by omega
  have lt : (a.label (rep x)).x < (a.label (rep y)).x := by
    rw [points x hx,points y hy]
    exact support.left x y xy hy
  have b := a.safe F ok (chosen x hx) (chosen y hy) (good x hx) (good y hy) lt
  rwa [time x y xy hy,points x hx,points y hy] at b

end EH26.Registers.Trace
