module

public import EH26.NoiseTwinSlot
public import EH26.SlackSchedule

/-! Simultaneous side and sampling estimates on the prepared clock. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Twin
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open Observe (Machine Trace Stage State start Clock beginAt block question marker live)
open Slack (Provider Memory Action Program beginPair)
open Slack.Slots
open Side (step room endStep bill Pass tiny chunk bank rate rate_nn overhead codes)
open scoped Classical
variable {k d C m s l : Nat} {S : Source k d} {G : Provider S.F C} {v : Nat → Rat} {z : Trace}
open EH25.Opt (cap)

theorem path_bound (hz : Occurs (law S G v m) z) {h r}
    (e : Param.cutoff d+1 ≤ 2^h) (c : codes k d ≤ 2^r) :
    Side.actual (M S G v) (initial S.F) (charge S G v h) z ≤
      (m:Rat)*overhead h r + rate d * (M S G v).tally (initial S.F) (clock S G v).count z := by
  rw [actual_eq hz]
  have b := total_le (List.range m)
    (fun s => total (chunk d s) (outlay S G v h z))
    (fun s => overhead h r + rate d * total (chunk d s) (regular S G v z))
    (fun s hs => slot hz (List.mem_range.mp hs) e c)
  rw [total_add,total_const,List.length_range,total_mul,← Side.grouped,← Side.grouped] at b
  apply Rat.le_trans b
  have := Rat.mul_le_mul_of_nonneg_left (regular_le hz) (rate_nn (Observe.hd S))
  grind

theorem side_bound (S : Source k d) (G : Provider S.F C) (v : Nat → Rat) (m : Nat) {h r}
    (e : Param.cutoff d+1 ≤ 2^h) (c : codes k d ≤ 2^r) :
    (M S G v).meter (initial S.F) ((clock S G v).record Action.sideCost) (2*beginAt d m) ≤
      (m:Rat)*overhead h r + 2*(d:Rat)*Param.trunc (cap k) S.F.q d := by
  apply Rat.le_trans (account S G v h m)
  have a := mono (law S G v m)
    (f:=Side.actual (M S G v) (initial S.F) (charge S G v h))
    (g:=fun z => (m:Rat)*overhead h r +
      rate d * (M S G v).tally (initial S.F) (clock S G v).count z)
    (fun _ hz => path_bound hz e c)
  rw [Law.add,Law.constant,Law.scale] at a
  apply Rat.le_trans a
  have j : (law S G v m).mean ((M S G v).tally (initial S.F) (clock S G v).count) ≤
      Param.rounds (cap k) S.F.q d :=
    (clock S G v).rounds _ _ (Observe.energy_start S)
  have b := Rat.mul_le_mul_of_nonneg_left j (rate_nn (Observe.hd S))
  unfold Param.trunc
  unfold rate at b ⊢
  rw [Rat.div_def] at b
  rw [Rat.div_def,Rat.div_def]
  grind

theorem budget (k : Nat) : Param.Eventually fun d =>
    ∀ S : Source k d, ∀ C : Nat, ∀ G : Provider S.F C, ∀ v m, 31*m ≤ C → SideBudget S G v m := by
  apply (Param.padded 1).map
  intro d hd S C G v m room
  rw [Nat.one_mul] at hd
  have a := side_bound S G v m (Side.index_bound hd) (Side.marker_size S)
  have b := Side.overhead_bound (d:=d) room
  unfold SideBudget
  grind

theorem both (k m : Nat) : Param.Eventually fun d =>
    ∀ S : Source k d, ∀ C : Nat, ∀ G : Provider S.F C, ∀ v, 31*m ≤ C →
      SideBudget S G v m ∧ ∀ (a : tag S G v m) (w : (source S G v m a).Sample),
      0 < Param.sampleSize d ∧ Param.sampleSize d ≤ S.F.q ∧
        (source S G v m a).Quiet w (price S G v) (Param.sampleSize d) := by
  apply ((budget k).and (Prepared.slots k m)).map
  intro d h S C G v room
  exact ⟨h.1 S C G v m room,h.2 S C G v (calendar S.F m)⟩

end EH26.Noise.Twin
