module

public import EH26.NoiseTwinTicks

/-! A real force requires the entire slot of preceding regular actions.
Posterior monotonicity is used at the even physical instants. -/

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

theorem regular_nn (S : Source k d) (G : Provider S.F C) (v : Nat → Rat) (z : Trace) (i : Nat) :
    0 ≤ regular S G v z i :=
  (clock S G v).nonnegative (beginPair (state S G v z i))

theorem force (hz : Occurs (law S G v m) z) (hs : s < m) (h : Nat) :
    outlay S G v h z (step d s (Param.cutoff d)+1) ≤
    rate d * total (List.range (Param.cutoff d)) (fun l => regular S G v z (step d s l+1)) := by
  let t := Param.cutoff d
  let i := step d s t
  let P := (state S G v z (i+1)).1
  let f := fun l => regular S G v z (step d s l+1)
  have p := Observe.hd S
  have r := rate_nn p
  have nn : 0 ≤ total (List.range t) f := total_nonneg _ _ fun _ _ => regular_nn ..
  have b := (odd hz hs (Nat.le_refl t) h).1
  rw [b]
  split
  · rename_i e
    have go : post S G v z (2*i) < v (s+1) := e.1
    apply Rat.le_trans (Observe.force_fee S P)
    by_cases liveNow : 1 < P.xs.length
    · have y : total (List.range t) f = (t:Rat) := by
        have w : total (List.range t) f = total (List.range t) (fun _ => 1) := by
          apply total_eq
          intro l hl
          have b := List.mem_range.mp hl
          have h1 : step d s l ≤ i := by unfold i step; omega
          have h2 : i+1 ≤ beginAt d m :=
            Nat.le_trans (by omega : i+1 ≤ i+2) (room d hs (Nat.le_refl _))
          have w := (later hz (Nat.mul_le_mul_left 2 (Nat.succ_le_succ h1))
            (Nat.mul_le_mul_left 2 h2)).1.length_le
          have act : post S G v z (2*step d s l) < v (s+1) :=
            by have := increases hz (Nat.mul_le_mul_left 2 h1) (by omega); grind
          have a : 1 < (state S G v z (step d s l+1)).1.xs.length :=
            Nat.lt_of_lt_of_le liveNow w
          unfold f
          rw [(odd hz hs (Nat.le_of_lt b) h).2,if_pos ⟨act,Nat.ne_of_lt b⟩,live,bit_yes a]
        rw [w,total_const,List.length_range,Rat.mul_one]
      change _ ≤ rate d * total (List.range t) f
      rw [live,bit_yes liveNow,Rat.mul_one,y,rate,Rat.div_mul_cancel
        (Rat.ne_of_gt (Rat.natCast_pos.mpr (Param.cutoff_pos p)))]
      exact Rat.le_refl
    rw [live,bit_no liveNow,Rat.mul_zero]
    exact Rat.mul_nonneg r nn
  exact Rat.mul_nonneg r nn

theorem odd_bound (hz : Occurs (law S G v m) z) (hs : s < m) (h : Nat) :
    total (List.range (Param.cutoff d+1)) (fun l => outlay S G v h z (step d s l+1)) ≤
    rate d * total (List.range (Param.cutoff d+1)) (fun l => regular S G v z (step d s l+1)) := by
  let t := Param.cutoff d
  have q : total (List.range t) (fun l => outlay S G v h z (step d s l+1)) =
      total (List.range t) (fun _ => 0) := by
    apply total_eq
    intro l hl
    have a := List.mem_range.mp hl
    rw [(odd hz hs (Nat.le_of_lt a) h).1,if_neg (fun z => Nat.ne_of_lt a z.2)]
  rw [List.range_succ,total_append,total_append,q,total_const,Rat.mul_zero,Rat.zero_add]
  simp only [total,Rat.add_zero]
  apply Rat.le_trans (force hz hs h)
  apply Rat.mul_le_mul_of_nonneg_left _ (rate_nn (Observe.hd S))
  have := regular_nn S G v z (step d s (Param.cutoff d)+1)
  grind

end EH26.Noise.Twin
