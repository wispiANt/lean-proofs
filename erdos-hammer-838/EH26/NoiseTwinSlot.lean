module

public import EH26.NoiseTwinOdd

/-! Sum in action time, before the projection back to physical time. -/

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

theorem bank_le (S : Source k d) (G : Provider S.F C) (v : Nat → Rat) (z : Trace) (s : Nat) :
    bank d s (regular S G v z) ≤ total (chunk d s) (regular S G v z) := by
  rw [Side.split]
  have p := total_nonneg (List.range (Param.cutoff d+1))
    (fun l => regular S G v z (step d s l)) (fun _ _ => regular_nn ..)
  have t := regular_nn S G v z (endStep d s)
  grind

theorem even_bound (hz : Occurs (law S G v m) z) (hs : s < m) {h}
    (e : Param.cutoff d+1 ≤ 2^h) :
    total (List.range (Param.cutoff d+1)) (fun l => outlay S G v h z (step d s l)) ≤
      (h:Rat)+4 := by
  have b := Side.at_most_one (List.nodup_range (n:=Param.cutoff d+1)) (success S G v z s)
    (fun _ hl _ hj => unique hz hs (Nat.le_of_lt_succ (List.mem_range.mp hl))
      (Nat.le_of_lt_succ (List.mem_range.mp hj)))
  have a := Rat.mul_le_mul_of_nonneg_left b
    (show 0 ≤ (h:Rat)+2 by have := Rat.natCast_nonneg (a:=h); grind)
  have u := total_eq (List.range (Param.cutoff d+1))
    (fun l => outlay S G v h z (step d s l))
    (fun l => ((h:Rat)+2)*bit (success S G v z s l)+2*tiny h)
    (fun _ hl => even hz hs (Nat.le_of_lt_succ (List.mem_range.mp hl)) h)
  rw [u,total_add,total_mul,total_const,List.length_range]
  have := Side.discount e
  grind

theorem slot (hz : Occurs (law S G v m) z) (hs : s < m) {h r}
    (e : Param.cutoff d+1 ≤ 2^h) (c : codes k d ≤ 2^r) :
    total (chunk d s) (outlay S G v h z) ≤
      overhead h r + rate d * total (chunk d s) (regular S G v z) := by
  have a : bank d s (outlay S G v h z) ≤ rate d * bank d s (regular S G v z) :=
    odd_bound hz hs h
  have b := Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left (bank_le S G v z s)
    (rate_nn (Observe.hd S)))
  have := last hz hs h r c
  have := even_bound hz hs e
  rw [Side.split]
  unfold overhead
  grind

end EH26.Noise.Twin
