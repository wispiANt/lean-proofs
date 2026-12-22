module

public import EH26.LayoutFit

/-! Displacement for the real interval model. A rational thinning costs at most 1/r, added to the empirical displacement allowance. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

open Lean.Grind.OrderedRing
open Analytic (nnProd leSum subSum constSum mapSum label avg cell unit castLe invEq reduce)
open EH25.Opt (cap)
variable {k d t i T r : Nat} {F : Frame k d} {P : Posterior F}

def Packet.transport {B : Assignment P (P.Separated t i)} {δ : R} (D : Packet B T δ) :
    Analytic.Transport B T δ where
  push j x := D.action (B.source j x)
  mono _ hj _ hx f g h := D.mono_on (B.pool_mem hj hx) f g (fun z hz _ => h _ (D.finish z hz))
  add _ _ _ _ := D.add _
  scale _ _ _ _ := D.scale _
  unit _ hj _ hx := D.one (B.pool_mem hj hx)
  fits _ hj := D.fits hj
  dominated := D.dominated
  loss := D.loss

theorem transport (B : Assignment P (P.Separated t i)) (light : ∀ z ∈ P.xs, 2*(T:Rat)*P.μ z ≤ 1)
    (ht : 0 < t) (pr : 4 ≤ r) (fine : T = t * r^(cap k+1)) (hi : i < F.q) :
    Nonempty (Analytic.Transport B T (rat ((((cap k+1)^2*11+1:Nat):Rat)/(r:Rat)))) := by
  obtain ⟨D⟩ := packet B light ht pr fine hi
  exact ⟨D.transport⟩

end EH26.Slack.Construction
