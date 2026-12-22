module

public import EH26.SlackBudget

/-! Substitute paired actions in the threshold and marker clock. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

variable {C : Nat}

namespace Slots
variable (S : Source k d) (G : Provider S.F C) (v : Nat → Rat)

def clock : Program S.F Observe.Clock C where
  action s :=
    let t := s.2.1
    if t%block d = 2*(Param.cutoff d+1) then .side _ (marker S s.1).see
    else if t%block d%2 = 0 then .side _ (question s.1 (v (t/block d+1)))
    else if s.2.2 then
      if t%block d = 2*Param.cutoff d+1 then .side Point id
      else choose G s.1
    else .side Unit (fun _ => ())
  move s j := (s.2.1+1,negative s.1 (v (s.2.1/block d+1)) j)

def M := (clock S G v).machine

def initial (F : Frame k d) := beginPair (start F)

def path (z : Trace) (i : Nat) := (M S G v).atTime (initial S.F) z i
def post (z : Trace) (i : Nat) := (path S G v z i).1.μ z.2
def law (m : Nat) := (M S G v).run (initial S.F) (2*beginAt d m)
def state (z : Trace) (i : Nat) : State S.F Observe.Clock :=
  ((path S G v z (2*i)).1,(path S G v z (2*i)).2.1)

def turn (z : Trace) (i : Nat) := (M S G v).turn (path S G v z i)
def width (z : Trace) (i : Nat) :=
  if (turn S G v z i).active < S.F.q then (turn S G v z i).C.width z.2 else 1
def tax (z : Trace) (i : Nat) := Slack.tax (turn S G v z i) (z.1[i]?.getD 0) z.2

variable {S G v} {m : Nat} {z : Trace}

theorem both (s : State S.F (Memory S.F Observe.Clock)) (h : s.2.2 = none) (j r : Nat) :
    ((M S G v).step ((M S G v).step s j) r).2 =
      ((s.2.1.1+1,negative s.1 (v (s.2.1.1/block d + 1)) j),none) := by
  rcases s with ⟨P,u,o⟩
  change o = none at h
  subst o; rfl

theorem time (hz : Occurs (law S G v m) z) {i} (h : i ≤ beginAt d m) :
    (path S G v z (2*i)).2.1.1 = i ∧ (path S G v z (2*i)).2.2 = none := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨t,e⟩ := ih (by omega)
    obtain ⟨j,_,a,_⟩ := (M S G v).answered hz
      (show 2*i < 2*beginAt d m by omega)
    obtain ⟨r,_,b,_⟩ := (M S G v).answered hz
      (show 2*i+1 < 2*beginAt d m by omega)
    unfold path at *
    rw [Nat.mul_succ,b,a]
    rw [both (G:=G) (v:=v) _ e,t]; exact ⟨rfl,rfl⟩

theorem first (hz : Occurs (law S G v m) z) {i} (h : i ≤ beginAt d m) :
    turn S G v z (2*i) = ((clock S G v).action (state S G v z i)).first := by
  have e := (time hz h).2
  unfold turn
  have f (s : State S.F (Memory S.F Observe.Clock)) (q : s.2.2 = none) :
      (M S G v).turn s = ((clock S G v).action (s.1,s.2.1)).first := by
    rcases s with ⟨P,u,o⟩
    change o = none at q
    subst o; rfl
  exact f _ e

theorem second (hz : Occurs (law S G v m) z) {i} (h : i < beginAt d m)
    (f : (P : Posterior S.F) → Stage P → Rat) :
    ∃ j, f (path S G v z (2*i+1)).1 (turn S G v z (2*i+1)) =
      f _ (((clock S G v).action (state S G v z i)).second j) := by
  obtain ⟨j,_,a,_⟩ := (M S G v).answered hz
    (show 2*i < 2*beginAt d m by omega)
  refine ⟨j,?_⟩
  have e : path S G v z (2*i) = beginPair (state S G v z i) := by
    exact Prod.ext rfl (Prod.ext rfl (time hz (Nat.le_of_lt h)).2)
  have q : path S G v z (2*i+1) = (clock S G v).half (state S G v z i) j := by
    exact a.trans ((congrArg (fun s => (M S G v).step s j) e).trans rfl)
  unfold turn
  rw [q]
  change f _ ((clock S G v).machine.turn _) = _
  rw [Program.next]; rfl

theorem charged (hz : Occurs (law S G v m) z) {i} (h : i < 2*beginAt d m) :
    0 < tax S G v z i ∧ tax S G v z i ≤ 1 ∧
      post S G v z (i+1)*width S G v z i*tax S G v z i = post S G v z i ∧
      post S G v z i ≤ post S G v z (i+1) := by
  obtain ⟨a,ha,e,u⟩ := (M S G v).answered hz h
  have r := (M S G v).label hz (i+1)
  rw [e] at r
  let Y := turn S G v z i
  rw [tax,u,post]; unfold path; rw [e]
  exact ⟨(tax_range Y ha r).1,(tax_range Y ha r).2,paid Y ha r,(nonincrease Y ha r).2⟩

theorem increases (hz : Occurs (law S G v m) z) {i j} (a : i ≤ j) (b : j ≤ 2*beginAt d m) :
    post S G v z i ≤ post S G v z j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Rat.le_refl
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; exact Rat.le_refl
    exact Rat.le_trans (ih (by omega) (by omega)) (charged hz b).2.2.2

end Slots
end EH26.Slack
