module

public import EH26.ParamRare
public import EH26.SlackFlag

/-! Strict density and relative flag bounds imply the actual dyadic
supplement allowance for all sufficiently late rounded plans. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open Cells.Grid (loglog)

namespace Layout
variable (A : Layout P t i) (B : Windows P.xs (P.Separated t i))

def infoR (j : Point → Nat) := sumR P.xs (fun x =>
  R.rat (P.μ x) * (R.rat ((j x:Rat)+1) - R.rat ((2:Rat)^j x) *
    (A.hi (P.square t i x) - A.lo (P.square t i x))))

def info (j : Point → Nat) (n : Nat) := total P.xs (fun x =>
  A.mass n x * Potential.line (j x) (A.u n (P.square t i x)))

theorem info_limit (j : Point → Nat) : Approaches (A.info j) (A.infoR j) := by
  unfold info infoR
  apply Approaches.sum
  intro x hx
  exact (A.tends hx).mul ((Approaches.fixed _).sub ((Approaches.fixed _).mul
    ((Approaches.approx _).sub (Approaches.approx _))))

def StrictBudget (C : Nat) :=
  ∃ j : Point → Nat, A.flagR B * R.rat ((loglog d:Rat)^3) < R.rat C * A.infoR j

variable {A B} {n : Nat} (v : A.Ready B n)

theorem info_le (j : Point → Nat) : A.info j n ≤ information (Stage.observe (plan v)) := by
  change (posterior v).avg (fun x => Potential.line (j x) (A.u n (P.square t i x))) ≤ _
  apply Posterior.mono
  intro x hx
  rw [← same v hx]
  exact Potential.lower ((plan v).channel.pos x hx) _

end Layout
end EH26.Slack
