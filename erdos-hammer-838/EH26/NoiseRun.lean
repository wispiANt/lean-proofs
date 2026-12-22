module

public import EH26.NoiseShape

/-! Lift a stage book to the empirical joint law of an arbitrary
calendar. The history filtration uses one step per ordinary answer. -/

@[expose] public section
noncomputable section
namespace EH26.Noise
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical
variable {X : Type} {k d T : Nat} {F : Frame k d}
abbrev Row := Laws.Path Trace

structure Run (F : Frame k d) (X : Type) (T : Nat) where
  M : Machine F X
  s : State F X
  n : Nat
  c : Machine.Calendar F n
  a : Machine.Labels M s n c
  w : (M.source s n c a).Sample
  book : ∀ b, Shape (M.turn b) T
  calibrated : (M.source s n c a).Calibrated (M.charge s)

namespace Run
variable (R : Run F X T)

abbrev S := R.M.source R.s R.n R.c R.a
abbrev xs := R.w.xs

def state (u : Nat) (x : Row) := R.M.atTime R.s x.1 u
def stage (u : Nat) (x : Row) := R.M.turn (R.state u x)
def active (u : Nat) (x : Row) := (R.stage u x).active
def page (u : Nat) (x : Row) := R.book (R.state u x)
def hist (u : Nat) := Laws.code R.xs (fun x => x.1.1.take u)
def event (a : List Nat) (i : Nat) := R.S.event R.w (Laws.pick a) i
def signal (i : Nat) (x : Row) :=
  (R.page (i/F.q) x).stat (i%F.q) ((x.1.1.drop (i/F.q)).headD 0)
def midpoint (i : Nat) (x : Row) :=
  2 * (R.page (i/F.q) x).left (i%F.q) x.1.2 + R.M.charge R.s i x.1 - 1
def earlier (a : List Nat) (i : Nat) (x : Row) :=
  (R.S.prev i (Laws.pick a)).map fun j => R.S.cell j x.1

theorem erase (a : List Nat) {i : Nat} (hi : i ∈ R.S.times) {x} (hx : x ∈ R.xs) :
    prob R.xs (R.event a i).before (R.event a i).cell x ((R.event a i).cell x) =
    prob R.xs (pair (R.event a i).base (R.earlier a i)) (R.event a i).cell x
      ((R.event a i).cell x) := by
  let p := Laws.pick a
  have e := R.S.erased R.w false p hi hx
  refine Eq.trans ?_ (e.trans ?_)
  · apply congrFun (Laws.equal_prob _ _ _ _ _ ?_)
    intro y hy
    rw [R.S.key_eq R.w hy hx]
    simp [event,R.S.before_eq R.w hy hx,Laws.Source.reveal,p]
  · apply congrFun (Laws.equal_prob _ _ _ _ _ ?_)
    intro y hy
    simp only [pair,Prod.mk.injEq,Laws.Source.short,Laws.Source.compact,Laws.Source.reveal,
      event,R.S.base_eq R.w hy hx,Laws.Source.Same,earlier,p]
    grind

theorem time {i} (hi : i ∈ R.S.times) : i/F.q < R.n := R.c.bound i hi

theorem label {x} (hx : x ∈ R.xs) (u : Nat) : x.1.2 ∈ (R.state u x).1.xs :=
  R.M.label (R.w.support x hx).1 u

theorem fixed {x y : Row} {u b : Nat} (le : u ≤ b)
    (h : x.1.1.take b = y.1.1.take b) : R.state u x = R.state u y :=
  congrArg (R.M.follow R.s) (Machine.shrink (z:=x.1) (w:=y.1) le h)

theorem same {a : List Nat} {i} {x y} (hx : x ∈ R.xs) (hy : y ∈ R.xs)
    (h : (R.event a i).base x = (R.event a i).base y) :
    x.1.1.take (i/F.q) = y.1.1.take (i/F.q) ∧ x.2 i = y.2 i := by
  obtain ⟨u,v⟩ := (R.S.base_eq R.w hx hy _ _).mp h
  exact ⟨(R.M.agreement R.s R.n (i:=i) (R.w.support x hx).1 (R.w.support y hy).1).mp u,v⟩

theorem small (a : List Nat) (i) (x) (hx : x ∈ R.xs) : (R.event a i).cell x < (T+1)^2 :=
  (R.page _ x).small _ _ (R.label hx _)

theorem rank_eq (a : List Nat) {i : Nat} (hi : i ∈ R.S.times) {x} (hx : x ∈ R.xs) :
    rank R.xs (R.event a i) x = R.midpoint i x := by
  let u := i/F.q
  let r := i%F.q
  apply packed R.xs (R.event a i) (fun y => (R.page u y).left r y.1.2)
    (fun y => R.M.charge R.s i y.1) (R.small a i) hx
  · intro y hy _
    exact (R.page u y).range r (Nat.mod_lt _ F.many) _ (R.label hy u)
  · intro y hy e z hz b lt
    obtain ⟨h,t⟩ := R.same hy hz (e.trans b.symm)
    have v := R.fixed (Nat.le_refl u) h
    have m := R.label hy u
    have j : Occurs ((R.M.turn (R.state u y)).aux r y.1.2) (y.2 i) :=
      (R.w.support _ hy).2 i hi
    change (R.M.turn (R.state u y)).cell r y.1.2 < (R.M.turn (R.state u z)).cell r z.1.2 at lt
    change (R.book (R.state u y)).left r _ + (R.M.turn (R.state u y)).price r _ ≤
      (R.book (R.state u z)).left r _
    rw [v] at m j lt ⊢
    rw [t] at j
    exact (R.page u z).packed r _ m _ (R.label hz _) _ j ((R.w.support _ hz).2 i hi) lt
  · intro y hy _
    exact R.S.old_price R.w R.calibrated hi hy

end Run
end EH26.Noise
