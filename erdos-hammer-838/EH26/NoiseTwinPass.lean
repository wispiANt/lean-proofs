module

public import EH26.NoiseTwinMeter

/-! Threshold persistence with an intervening second answer. -/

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

theorem later (hz : Occurs (Slack.Slots.law S G v m) z) {i j : Nat}
    (le : i ≤ j) (u : j ≤ 2*beginAt d m) :
    (Slack.Slots.path S G v z j).1.xs.Sublist (Slack.Slots.path S G v z i).1.xs ∧
    ∀ x ∈ (Slack.Slots.path S G v z j).1.xs,
      (Slack.Slots.path S G v z i).1.μ x ≤ (Slack.Slots.path S G v z j).1.μ x := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    exact ⟨List.Sublist.refl _,fun _ _ => Rat.le_refl⟩
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]
      exact ⟨List.Sublist.refl _,fun _ _ => Rat.le_refl⟩
    obtain ⟨sub,mu⟩ := ih (by omega) (by omega)
    obtain ⟨a,ha,t,_⟩ := Machine.answered (Slack.Slots.M S G v) hz u
    let A := (Slack.Slots.M S G v).turn (Slack.Slots.path S G v z j)
    have b := (A.range ha).1
    have r : (Slack.Slots.path S G v z (j+1)).1 = A.after a := congrArg Prod.fst t
    rw [r]
    exact ⟨b.trans sub,fun x hx => Rat.le_trans (mu x (b.subset hx)) (Observe.nonincrease A ha hx).2⟩


def success (S : Source k d) (G : Provider S.F C) (v : Nat → Rat) (z : Trace) (s l : Nat) :=
  Pass (state S G v z (step d s l)).1 (v (s+1)) z.2

theorem passed (hz : Occurs (law S G v m) z) (hs : s < m) (hl : l ≤ Param.cutoff d)
    (a : success S G v z s l) :
    ∀ x ∈ (path S G v z (2*step d s l+1)).1.xs,
      v (s+1) ≤ (path S G v z (2*step d s l+1)).1.μ x := by
  let i := step d s l
  let P := (state S G v z i).1
  let f := question P (v (s+1))
  let A := Stage.plain P f
  have u : i < beginAt d m := Nat.lt_of_succ_lt (room d hs hl)
  have y := (M S G v).label hz (2*i+1)
  obtain ⟨j,hj,t,_⟩ := Machine.answered (M S G v) hz (show 2*i < 2*beginAt d m by omega)
  have q : turn S G v z (2*i) = A := by
    rw [first hz (Nat.le_of_lt u)]
    unfold i step; rw [ask hz hs hl]; rfl
  change Occurs (turn S G v z (2*i)).law j at hj
  rw [q] at hj
  have e : (path S G v z (2*i+1)).1 = A.after j := by
    change ((M S G v).atTime (initial S.F) z (2*i+1)).1 = _
    rw [t]
    exact congrArg (fun B : Stage P => B.after j) q
  change z.2 ∈ (path S G v z (2*i+1)).1.xs at y
  rw [e] at y ⊢
  intro x hx
  apply Rat.le_trans _ (Observe.nonincrease A hj hx).2
  obtain ⟨r,hr,rfl⟩ := (Observe.in_image ..).mp hj
  erw [A.next hr] at y hx
  have b : f x = f z.2 := ((A.C.mem hr).mp hx).2.trans ((A.C.mem hr).mp y).2.symm
  exact of_decide_eq_true (b.trans (decide_eq_true a.2))

theorem unique (hz : Occurs (law S G v m) z) (hs : s < m) {l j}
    (hl : l ≤ Param.cutoff d) (hj : j ≤ Param.cutoff d)
    (a : success S G v z s l) (b : success S G v z s j) : l = j := by
  have w (l j) (hl : l ≤ Param.cutoff d) (hj : j ≤ Param.cutoff d)
      (a : success S G v z s l) (b : success S G v z s j) (lt : l < j) : False := by
    obtain ⟨x,hx,p⟩ := b.1
    obtain ⟨sub,mu⟩ := later hz (i:=2*step d s l+1) (j:=2*step d s j) (by unfold step; omega)
      (by have := room d hs hj; omega)
    exact Rat.not_lt.mpr (Rat.le_trans (passed hz hs hl a x (sub.subset hx)) (mu _ hx)) p
  exact Nat.le_antisymm (Nat.le_of_not_lt (w _ _ hj hl b a)) (Nat.le_of_not_lt (w _ _ hl hj a b))

end EH26.Noise.Twin
