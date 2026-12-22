module

public import EH26.TrajectoryReplay

/-! Interpret the actual batched classes computed by EH25. Empty
visits and either orientation are allowed. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.VisitTree
open EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni EH25.SweepOnline

variable {A D U Z B C S W V T F L : Type}
  {p : Spec A D U Z B C S W V} (t : Table A D U)

theorem stable_goal (n : Nat) :
    Stable (List.range n) (p.tests.goal n (expand t)) := by
  intro c c' s s' hc hs
  unfold Tests.goal
  apply exists_congr
  intro w
  apply exists_congr
  intro v
  apply and_congr
  · exact forall_congr' fun i => forall_congr' fun hi => by
      rw [hc i (List.mem_range.mpr hi),hs i (List.mem_range.mpr hi)]
  · refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun ij =>
      forall_congr' fun hj => ?_
    have hi := List.mem_range.mpr (Nat.lt_trans ij hj)
    rw [hc i hi,hs i hi,hc j (List.mem_range.mpr hj),hs j (List.mem_range.mpr hj)]

theorem stable_play (is : List Nat) (events : List (Event A))
    (inside : ∀ e ∈ events, e.1 ∈ is)
    {k : (Nat → C) → (Nat → S) → Prop} (h : Stable is k) :
    Stable is ((p.moves.many (expand t)).play events k) := by
  induction events with
  | nil => exact h
  | cons e es ih =>
    have m := inside e (by simp)
    intro c c' s s' hc hs
    rw [Game.play,Game.play]
    apply exists_congr
    intro z
    apply forall_congr'
    intro b
    simp only [Local.many,hc _ m,hs _ m]
    apply forall_congr'
    intro _
    apply ih (fun y hy => inside y (by simp [hy]))
    · intro i hi
      simp [put,hc i hi]
    · intro i hi
      simp [put,hs i hi]

variable [Lean.Grind.Field F] [LT F] {a : Render p (ops F) T} [DecidableEq A]
  (as : List A) (n : Nat)

def rest (ks : List Nat) :=
  (p.moves.many (expand t)).play (ks.flatMap (passList as (chrono t) n)).flatten
    (p.tests.goal n (expand t))

theorem rest_stable (ks : List Nat) :
    Stable (List.range n) (rest (p:=p) t as n ks) := by
  apply stable_play t _ _ _ (stable_goal t n)
  intro e he
  obtain ⟨v,hv,m⟩ := List.mem_flatten.mp he
  obtain ⟨k,_,r⟩ := List.mem_flatMap.mp hv
  exact List.mem_range.mpr (pass_mem.mp (List.mem_flatten.mpr ⟨v,r,m⟩)).1

namespace Board
variable (d : Board a L)

def step (k : Nat) := d.after t.1.1 (members as (chrono t) k) (!forwards as (chrono t) k)
def position (ks : List Nat) : Goal L F :=
  fun r v => rest (p:=p) t as n ks (d.codes r) (d.states r v)

theorem pass [Inhabited Z] (k : Nat) (ks : List Nat) :
    d.position t as n (k::ks) =
    (d.round t.1.1 (members as (chrono t) k) (!forwards as (chrono t) k)).predecessor
      (List.range n) ((d.step t as k).position t as n ks) := by
  funext r v
  let back := !forwards as (chrono t) k
  let is := orient back (List.range n)
  let xs := members as (chrono t) k
  let l := d.round t.1.1 xs back
  let g := rest (p:=p) t as n ks
  have eq : (passList as (chrono t) n k).flatten =
      is.flatMap (fun i => xs.map fun x => (i,x)) := by
    unfold passList
    rw [← List.flatMap_def]
    have f : (if forwards as (chrono t) k then List.range n else (List.range n).reverse) = is := by
      unfold is back
      cases forwards as (chrono t) k <;> rfl
    rw [f]
    rfl
  have nd : is.Nodup := by
    unfold is
    cases back
    · exact List.nodup_range
    exact List.pairwise_reverse.mpr (List.nodup_range.imp (fun h => Ne.symm h))
  have stable : Stable is g := by
    unfold is orient
    split
    · simpa only [Stable,List.mem_reverse] using rest_stable (p:=p) t as n ks
    exact rest_stable t as n ks
  apply propext
  unfold position
  rw [rest,List.flatMap_cons,List.flatten_append,Game.play_append,eq]
  rw [d.scan xs back r v t is nd _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)]
  constructor
  · intro h
    obtain ⟨pol,w⟩ := l.policy r is _ h
    exact ⟨pol,fun ts run =>
      (d.realized t.1.1 xs back r v is nd g stable pol ts run).mp (w ts run)⟩
  · rintro ⟨pol,w⟩
    exact l.traverse r pol pol.start is _ (fun ts run =>
      (d.realized t.1.1 xs back r v is nd g stable pol ts run).mpr (w ts run))

theorem prepend [Inhabited Z] (k : Nat) (ks : List Nat) :
    Wins (List.range n) d.sched (d.position t as n (k::ks)) ↔
    Wins (List.range n) (d.step t as k).sched ((d.step t as k).position t as n ks) := by
  rw [d.pass t as n k ks]
  rfl

end Board
end EH26.Trajectory.VisitTree
