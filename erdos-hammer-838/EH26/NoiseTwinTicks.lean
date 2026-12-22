module

public import EH26.NoiseTwinPass

/-! Side and regular charges in action time for the paired clock. -/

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

theorem stamp (hz : Occurs (law S G v m) z) {i} (e : i ≤ beginAt d m) :
    (state S G v z i).2.1 = i := (time hz e).1

theorem even (hz : Occurs (law S G v m) z) (hs : s < m) (hl : l ≤ Param.cutoff d)
    (h : Nat) :
    outlay S G v h z (step d s l) =
      ((h:Rat)+2)*bit (success S G v z s l) + 2*tiny h := by
  have e := stamp hz (Nat.le_trans (Nat.le_add_right _ _) (room d hs hl))
  obtain ⟨r,q⟩ := Clock.index (d:=d) s (2*l) (by unfold block; omega)
  have a : 2*l ≠ 2*(Param.cutoff d+1) := by omega
  unfold outlay levy
  rw [e]
  unfold step
  rw [r,q,if_pos (show 2*l ≠ 2*(Param.cutoff d+1) ∧ 2*l%2 = 0 from ⟨a,Nat.mul_mod_right ..⟩)]
  rfl

theorem free (P : Posterior S.F) (G : Provider S.F C) :
    (Slack.choose G P).sideCost = 0 := by
  unfold Slack.choose
  split
  · split
    · split <;> rfl
    rfl
  rfl

theorem odd (hz : Occurs (law S G v m) z) (hs : s < m) (hl : l ≤ Param.cutoff d)
    (h : Nat) :
    let i := step d s l
    let P := (state S G v z (i+1)).1
    let go := post S G v z (2*i) < v (s+1)
    outlay S G v h z (i+1) =
      (if go ∧ l = Param.cutoff d then Observe.fee (Stage.plain P id) else 0) ∧
    regular S G v z (i+1) = (if go ∧ l ≠ Param.cutoff d then live P else 0) := by
  intro i P go
  have a := room d hs hl
  have t := stamp hz (i:=i+1) (by unfold i; omega)
  have r : (i+1)%block d = 2*l+1 :=
    (Clock.index (d:=d) s (2*l+1) (by unfold block; omega)).1
  have u : (2*l+1)%2 ≠ 0 := by omega
  have b : (clock S G v).action (state S G v z (i+1)) =
      if go then if l = Param.cutoff d then .side Point id else Slack.choose G P
      else .side Unit (fun _ => ()) := Slack.Slots.odd hz hs hl
  unfold outlay regular levy
  rw [t,r,if_neg (fun p => u p.2),b]
  by_cases g : go
  · rw [if_pos g]
    by_cases p : l = Param.cutoff d
    · rw [if_pos p,if_pos ⟨g,p⟩,if_neg (fun o => o.2 p)]
      exact ⟨rfl,by simp only [Action.totalCost,Action.find,Action.split,Action.scan,Action.count,
        Rat.zero_add]⟩
    rw [if_neg p,if_neg (fun o => p o.2),if_pos ⟨g,p⟩]
    exact ⟨free (S:=S) P G,Action.active G P⟩
  rw [if_neg g,if_neg (fun o => g o.1),if_neg (fun o => g o.1)]
  exact ⟨Observe.no_fee _ _ (by intros; rfl),by
    simp only [Action.totalCost,Action.find,Action.split,Action.scan,Action.count,Rat.zero_add]⟩

theorem last (hz : Occurs (law S G v m) z) (hs : s < m) (h r : Nat)
    (code : codes k d ≤ 2^r) : outlay S G v h z (endStep d s) ≤ (r:Rat)+1 := by
  have b := Clock.advance (d:=d) hs
  have t := stamp hz (i:=endStep d s) (by unfold Side.endStep; unfold block at b; omega)
  have w : endStep d s % block d = 2*(Param.cutoff d+1) :=
    (Clock.index (d:=d) s _ (by unfold block; omega)).1
  let P := (state S G v z (endStep d s)).1
  let A := marker S P
  simp only [outlay,levy,clock,t,w,ne_eq,not_true_eq_false,false_and,
    if_false,if_true,Action.sideCost]
  exact Observe.alphabet P A.see A.code (fun x _ => A.cover x) r (Nat.le_trans A.length code)

end EH26.Noise.Twin
