module

public import EH26.NoisePrepared
public import EH26.SlackClock

/-! Specialization to any calendar and tape on the paired slot clock. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Prepared
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Slack.Slots
open scoped Classical

theorem valid {k d C : Nat} (S : Source k d) (G : Slack.Provider S.F C) (v : Nat → Rat)
    (b : State S.F Observe.Clock) : covered ((Slack.Slots.clock S G v).action b) := by
  simp only [Slack.Slots.clock]
  split
  · trivial
  split
  · trivial
  split
  · split
    · trivial
    exact choose G _
  trivial

theorem slots (k m : Nat) :
    Param.Eventually fun d => ∀ S : Source k d, ∀ C : Nat,
      ∀ G : Slack.Provider S.F C, ∀ v : Nat → Rat,
      ∀ (c : Machine.Calendar S.F (2*beginAt d m))
        (a : Machine.Labels (M S G v) (initial S.F) _ c)
        (w : ((M S G v).source (initial S.F) _ c a).Sample),
      0 < Param.sampleSize d ∧ Param.sampleSize d ≤ S.F.q ∧
        ((M S G v).source (initial S.F) _ c a).Quiet w
          ((M S G v).charge (initial S.F)) (Param.sampleSize d) := by
  apply (quiet k (10*m)).map
  intro d ready S C G v c a w
  refine ready S _ C _ (valid S G v) (start S.F) _ ?_ c a w
  have p := Param.cutoff_pos (Observe.hd S)
  have t := Nat.mul_le_mul_left m (show block d ≤ 5*Param.cutoff d from by unfold block; omega)
  unfold beginAt
  grind

end EH26.Noise.Prepared
