module

public import EH26.SlackExit

/-! Decay of the line test under pre-padding frequency. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Blueprint
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source EH25.Geo
open scoped Classical
variable {k d G Z C : Nat} {ρ : Rat} {hz : 0 < Z} {S : Band.Source k d}
variable (V : Blueprint S G hz) (g : Slack.Provider S.F C)
  (p : 0 < ρ) (w : (V.pairedRun g).Sample) (bad : Grid Observe.Trace → Bool)

def pairedUnusual (x : Grid Observe.Trace) :=
  decide (∃ a < (k-1)*Z, ¬Frequent (V.pairedRun g) (Slack.Slots.finishTime S.F.q d a) x)

theorem pairedLines (ok : ∀ x, bad x = false → V.pairedUnusual g x = false) :
    charge (Layout.trees w) ((V.pairedLayout g).line w bad p) ≤ lineRate k ((k-1)*Z) d ρ := by
  let s := V.pairedRun g
  let L := V.pairedLayout g
  let v := Laws.Clock.threshold S hz
  let tag := Slack.Slots.labels S g v V.pairedTape
  have b (a) (ha : a < (k-1)*Z) : Before w a (Early.pre s w (Slack.Slots.finishTime S.F.q d a)) :=
    (Slack.Slots.prefix_at S g v tag ha w).2
  have nn := nonneg d (Observe.hd S)
  apply L.lines w bad p _ b (Rat.mul_nonneg Rat.natCast_nonneg nn)
  intro a ha
  apply Early.fixed_estimate L.A (L.first w bad p) w (Slack.Slots.prefix_at S g v tag ha w).1
    (Slack.Slots.protected_at S g v tag ha) nn
  intro x _ h
  have u := ok _ (L.A.screened w bad V.pairedTape p h).2
  exact Classical.byContradiction fun e => (of_decide_eq_false u) ⟨a,ha,e⟩

end EH26.Dense.Blueprint
