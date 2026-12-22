module

public import EH26.AnalyticRates
public import EH26.LayoutAssignment

/-! A displacement only needs marginal laws at the individual positions.
The transport may lose mass, e.g. when a shift crosses a grid line. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Slack
open Geo.RealPlane Sweep.Scalar.Field.Uni
open Lean.Grind.OrderedRing
open scoped Classical
open Slack.Construction (snil scons sadd smul sright swap srat snn item restricted seq_sum szero)
open EH25.Opt (cap)
open Cells.Grid (loglog)
variable {k d t i : Nat} {F : Frame k d} {P : Posterior F}

open Slack.Construction (Assignment)

structure Transport (B : Assignment P (P.Separated t i)) (T : Nat) (δ : R) where
  push : Nat → Point → (Point → R) → R
  mono : ∀ j ∈ B.ids, ∀ x ∈ B.path j, ∀ f g : Point → R, (∀ y ∈ P.xs, f y ≤ g y) →
    push j x f ≤ push j x g
  add : ∀ j ∈ B.ids, ∀ x ∈ B.path j, ∀ f g : Point → R,
    push j x (fun y => f y + g y) = push j x f + push j x g
  scale : ∀ j ∈ B.ids, ∀ x ∈ B.path j, ∀ (a : R) (f : Point → R),
    push j x (fun y => a * f y) = a * push j x f
  unit : ∀ j ∈ B.ids, ∀ x ∈ B.path j, push j x (fun _ => 1) ≤ 1
  fits : ∀ j ∈ B.ids, ∀ A : Layout P T i,
    sumR (B.path j) (fun x => push j x (cell A)) ≤ 1
  dominated : ∀ f : Point → R, (∀ y ∈ P.xs, 0 ≤ f y) →
    sumR B.ids (fun j => B.q j * sumR (B.path j)
      (fun x => label B.W x * push j x f)) ≤ avg P f
  loss : sumR B.ids (fun j => B.q j * sumR (B.path j)
    (fun x => label B.W x * (1 - push j x (fun _ => 1)))) ≤ δ

end EH26.Analytic
