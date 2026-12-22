module

public import EH26.NoiseBudget
public import EH26.NoiseSlots
public import EH26.SlackThreshold

/-! The second instant of each paired action is free in the side ledger.
Read the first instant at the ordinary action index. -/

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

section
variable (S : Source k d) (G : Provider S.F C) (v : Nat → Rat) (h : Nat)

def levy (b : State S.F Clock) (x : Point) :=
  if b.2.1%block d ≠ 2*(Param.cutoff d+1) ∧ b.2.1%block d%2 = 0 then
    bill b.1 (v (b.2.1/block d+1)) h x
  else ((clock S G v).action b).sideCost

def charge (b : State S.F (Memory S.F Clock)) (x : Point) :=
  if b.2.2 = none then levy S G v h (b.1,b.2.1) x else 0

theorem fee_le (b : State S.F (Memory S.F Clock)) :
    (clock S G v).record Action.sideCost b ≤ b.1.avg (charge S G v h b) := by
  unfold charge
  rcases b with ⟨P,u,_|b⟩
  · change ((clock S G v).action (P,u)).sideCost ≤ _
    simp only [if_true,levy]
    by_cases e : u.1%block d ≠ 2*(Param.cutoff d+1) ∧ u.1%block d%2 = 0
    · simp only [if_pos e,clock,if_neg e.1,if_pos e.2,Action.sideCost]
      exact Side.threshold ..
    simp only [if_neg e,Posterior.const]
    exact Rat.le_refl
  simp only [reduceCtorEq,if_false,Posterior.const]
  exact Rat.le_refl

theorem account (m : Nat) :
    (M S G v).meter (initial S.F) ((clock S G v).record Action.sideCost) (2*beginAt d m) ≤
    (law S G v m).mean (Side.actual (M S G v) (initial S.F) (charge S G v h)) := by
  rw [law,← Side.expected]
  exact Machine.meter_le _ _ _ _ _ (fee_le S G v h)

def regular (z : Trace) (i : Nat) :=
  ((clock S G v).action (state S G v z i)).totalCost
def outlay (z : Trace) (i : Nat) := levy S G v h (state S G v z i) z.2

end

theorem odd_phase (hz : Occurs (law S G v m) z) {i} (e : i < beginAt d m) :
    (path S G v z (2*i+1)).2.2 ≠ none := by
  have a := (time hz (Nat.le_of_lt e)).2
  obtain ⟨j,_,b,_⟩ := (M S G v).answered hz (show 2*i < 2*beginAt d m by omega)
  have f (s : State S.F (Memory S.F Clock)) (h : s.2.2 = none) :
      ((M S G v).step s j).2.2 ≠ none := by
    rcases s with ⟨P,u,o⟩
    change o = none at h
    subst o; exact nofun
  unfold Slack.Slots.path
  rw [b]
  exact f _ a

theorem actual_eq (hz : Occurs (law S G v m) z) (h : Nat) :
    Side.actual (M S G v) (initial S.F) (charge S G v h) z =
      total (List.range (beginAt d m)) (outlay S G v h z) := by
  rw [Side.actual,((M S G v).valid hz).1,List.range_eq_range',Side.paired]
  simp only [Nat.zero_add]
  have e : total (List.range (beginAt d m)) (fun i => charge S G v h (path S G v z (2*i+1)) z.2) =
      total (List.range (beginAt d m)) (fun _ => 0) :=
    total_eq _ _ _ fun _ hi => if_neg (odd_phase hz (List.mem_range.mp hi))
  unfold Slack.Slots.path at e
  rw [e,total_const,Rat.mul_zero,Rat.add_zero]
  apply total_eq
  intro i hi
  exact if_pos (time hz (Nat.le_of_lt (List.mem_range.mp hi))).2

theorem count_eq (hz : Occurs (law S G v m) z) {i} (e : i ≤ beginAt d m) :
    (clock S G v).count (path S G v z (2*i)) = regular S G v z i := by
  have h : path S G v z (2*i) = beginPair (state S G v z i) :=
    Prod.ext rfl (Prod.ext rfl (time hz e).2)
  rw [h]; rfl

theorem regular_le (hz : Occurs (law S G v m) z) :
    total (List.range (beginAt d m)) (regular S G v z) ≤
      (M S G v).tally (initial S.F) (clock S G v).count z := by
  rw [Machine.tally,((M S G v).valid hz).1,List.range_eq_range' (n:=2*beginAt d m),Side.paired]
  simp only [Nat.zero_add]
  have a : total (List.range (beginAt d m)) (regular S G v z) =
      total (List.range (beginAt d m)) (fun i => (clock S G v).count (path S G v z (2*i))) :=
    total_eq _ _ _ fun _ hi => (count_eq hz (Nat.le_of_lt (List.mem_range.mp hi))).symm
  rw [a]
  have p := total_nonneg (List.range (beginAt d m))
    (fun i => (clock S G v).count (path S G v z (2*i+1)))
    (fun _ _ => Program.nonnegative ..)
  unfold Slack.Slots.path at p ⊢
  grind

end EH26.Noise.Twin
