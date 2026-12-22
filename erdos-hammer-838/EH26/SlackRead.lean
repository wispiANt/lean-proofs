module

public import EH26.DenseDiscard
public import EH26.SlackResult

/-! Actual nested marker readings at doubled slot boundaries. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Slots
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers
open Observe Geo.Words.Game.Marker
open EH26.Dense (instant earlier common_after later Album)
open scoped Classical
variable {k d N C : Nat} (S : Band.Source k d) (g : Provider S.F C) (v : Nat → Rat)

def drawing (a : Nat) (x : Observe.Trace) : Reading :=
  ⟨_,_,_,_,_,marker S (path S g v x (2*instant d a)).1⟩

def face (a : Nat) (x : Observe.Trace) := (drawing S g v a x).obs.see x.2

variable {S g v} {m : Nat} {x y : Observe.Trace} {a b : Nat}

theorem last_turn (hx : Occurs (law S g v m) x) (ha : a < m) :
    turn S g v x (2*instant d a) =
      Stage.plain (path S g v x (2*instant d a)).1 (drawing S g v a x).obs.see := by
  have u : 2*(Param.cutoff d+1) < block d := by unfold block; omega
  have e := time hx (Nat.le_of_lt (earlier (d:=d) ha))
  have r : instant d a % block d = 2*(Param.cutoff d+1) := (Observe.Clock.index a _ u).1
  rw [first hx (Nat.le_of_lt (earlier ha))]
  simp only [state,clock,e.1,r]
  rfl

theorem remembered (hx : Occurs (law S g v m) x) (ha : a < m)
    {y : Point} (hy : y ∈ (path S g v x (2*beginAt d (a+1))).1.xs) :
    (drawing S g v a x).obs.see y = face S g v a x := by
  have h := earlier (d:=d) ha
  obtain ⟨j,hj,w,_⟩ := Machine.answered _ hx (show 2*instant d a < 2*beginAt d m by omega)
  have px := Machine.label _ hx (2*instant d a+1)
  have hy' := later hx (show 2*instant d a+1 ≤ 2*beginAt d (a+1) by
    rw [EH26.Dense.next]; omega) (by rw [EH26.Dense.next]; omega) hy
  rw [w] at hy' px
  change y ∈ ((turn S g v x (2*instant d a)).after j).xs at hy'
  change x.2 ∈ ((turn S g v x (2*instant d a)).after j).xs at px
  change Occurs (turn S g v x (2*instant d a)).law j at hj
  rw [last_turn hx ha] at hj hy' px
  exact common_after hj hy' px

theorem nested (hx : Occurs (law S g v m) x) (lt : a < b) (hb : b < m)
    {p : Point} (hp : p ∈ (drawing S g v b x).light) :
    (drawing S g v a x).obs.see p = face S g v a x := by
  apply remembered hx (Nat.lt_trans lt hb)
  have u : beginAt d (a+1) ≤ instant d b :=
    Nat.le_trans (Nat.mul_le_mul_right (block d) lt) (Nat.le_add_right ..)
  have := earlier (d:=d) hb
  exact later hx (Nat.mul_le_mul_left 2 u) (by omega) (List.mem_filter.mp hp).1

theorem uniform (hx : Occurs (law S g v m) x) (hy : Occurs (law S g v m) y)
    (ha : a < m) (e : x.1.take (2*beginAt d (a+1)) = y.1.take (2*beginAt d (a+1))) :
    face S g v a x = face S g v a y := by
  have u : path S g v x (2*beginAt d (a+1)) = path S g v y (2*beginAt d (a+1)) :=
    congrArg ((M S g v).follow (initial S.F)) e
  have w : y.2 ∈ (path S g v x (2*beginAt d (a+1))).1.xs := by
    rw [u]; exact Machine.label _ hy _
  have h : path S g v x (2*instant d a) = path S g v y (2*instant d a) :=
    congrArg ((M S g v).follow (initial S.F))
      (Machine.shrink (z:=x) (w:=y) (Nat.mul_le_mul_left 2
        (Nat.le_of_lt (earlier (Nat.lt_succ_self _)))) e)
  have r : drawing S g v a x = drawing S g v a y := by unfold drawing; rw [h]
  exact (remembered hx ha w).symm.trans (by rw [r]; rfl)

def prior (d a : Nat) (x : Observe.Trace) := x.1.take (2*beginAt d a)

def album (S : Band.Source k d) (g : Provider S.F C) (v : Nat → Rat)
    (tag : Slots.tag S g v N) :
    Album (source S g v N tag) N (List Nat) where
  prior := prior d
  read := drawing S g v
  hours := rfl
  access := by
    intro a _
    have p : 0 < len d*S.F.q := Nat.mul_pos (by unfold len block; omega) S.F.many
    let j := 2*beginAt d a*S.F.q
    refine ⟨j,List.range' (j+1) (len d*S.F.q-1),?_,?_⟩
    · change List.range' j (len d*S.F.q) = _
      conv => lhs; rw [← Nat.sub_add_cancel p,List.range'_succ]
    · intro x hx y hy e
      have u := ((M S g v).agreement (initial S.F) (2*beginAt d N) (i:=j) hx hy).mp e
      rw [show j/S.F.q = 2*beginAt d a from Nat.mul_div_cancel _ S.F.many] at u
      exact u
  exit a ha _ hx _ hy e := uniform (S:=S) (g:=g) (v:=v) (m:=N) hx hy
    (Nat.lt_trans (Nat.lt_succ_self _) ha) e
  nested _ _ h hb _ hx _ hp := nested (S:=S) (g:=g) (v:=v) (m:=N) hx h hb hp

end EH26.Slack.Slots
