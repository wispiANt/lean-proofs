module

public import Std
public import EH25.SweepLocal

/-! The O2 reduction for abstract local marked games. Both orders,
refinements and chronological lists are chosen before play. -/

@[expose] public section
namespace EH25.SweepCodes
open SweepOrder SweepRamsey
variable {A D U Z B C S W V : Type}

/-- A fixed local specification. No decidability of the real move type
or of the tests is required for the equivalence. -/
structure Spec (A D U Z B C S W V : Type) where
  labels : List U
  prec : Rule A U
  moves : Local A U Z B C S
  tests : Tests A D U C S W V

namespace Spec
variable (p : Spec A D U Z B C S W V)

def initialC (r : Raw A D U) : Nat → C := p.moves.startC ∘ r.label
def initialS (r : Raw A D U) : Nat → S := p.moves.startS ∘ r.label

def rawWin (n : Nat) (r : Raw A D U) : Prop :=
  (∀ i, i < n → r.label i ∈ p.labels) ∧ Orders p.prec n r ∧
  ∃ xs, Listing r.chron n xs ∧
    (p.moves.many r).play xs (p.tests.goal n r) (p.initialC r) (p.initialS r)

def marked := ∀ n, 0 < n → ∃ r, p.rawWin n r

theorem closed : Closed p.labels (diagonal p.prec) p.rawWin := by
  refine ⟨fun _ _ _ h => h.1,fun _ _ _ h => h.2.1.proper,?_⟩
  intro m n _ r s e ind win
  obtain ⟨labels,orders,xs,listing,play⟩ := win
  refine ⟨fun i hi => ?_,orders.restrict ind,xs.filterMap (down e),listing.restrict ind,?_⟩
  · rw [← ind.label _ hi]
    exact labels _ (e.inside i hi)
  exact p.moves.delete_play ind _ _ (p.tests.drop ind) xs _ _ _ _
    (fun i hi => congrArg p.moves.startC (ind.label _ hi))
    (fun i hi => congrArg p.moves.startS (ind.label _ hi)) play

variable [DecidableEq A] [DecidableEq D]

def alternatives (as : List A) (ds : List D) :=
  (tables as ds p.labels).filter (test as ds (diagonal p.prec))

def sweepWin (as : List A) (t : Table A D U) : Prop :=
  let r := expand t
  ∀ n, 0 < n → (p.moves.many r).batch (runs as (chrono t) n)
    (p.tests.goal n r) (p.initialC r) (p.initialS r)

private theorem label_mem {as : List A} {ds : List D} {t : Table A D U}
    (ht : t ∈ tables as ds p.labels) : t.1.1 ∈ p.labels := by
  have left {X Y : Type} {l : List X} {m : List Y} {a : X × Y}
      (h : a ∈ product l m) : a.1 ∈ l := by
    obtain ⟨x,hx,s⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp s
    exact hx
  exact left (left ht)

/-- All lengths with possibly different refinements and orders reduce to
a single choice from an explicitly enumerated finite list of sweep games. -/
theorem reduction [Inhabited Z] (as : List A) (ds : List D)
    (ha : ∀ a, a ∈ as) (hd : ∀ d, d ∈ ds) (nd : as.Nodup) :
    p.marked ↔ ∃ t ∈ p.alternatives as ds, p.sweepWin as t := by
  rw [marked, uniform ha hd _ _ p.closed]
  constructor
  · rintro ⟨t,ht,ok,win⟩
    refine ⟨t,List.mem_filter.mpr ⟨ht,ok⟩,?_⟩
    intro n hn
    obtain ⟨_,_,xs,ord,h⟩ := win n hn
    have pass := ((Bool.and_eq_true _ _).mp ok).1
    rw [checked_game as ha nd pass n xs ord.sorted ord.all] at h
    exact h
  · rintro ⟨t,mem,play⟩
    obtain ⟨ht,ok⟩ := List.mem_filter.mp mem
    obtain ⟨ct,st⟩ := (test_iff ha hd _ _).mp ok
    refine ⟨t,ht,ok,?_⟩
    intro n hn
    refine ⟨fun _ _ => p.label_mem ht,Orders.expand
      ((proper_expand _ _ _).mpr ⟨ct n,st n⟩),(runs as (chrono t) n).flatten,
      ⟨(ct 3).sorted_runs ha nd n,(ct 3).runs_mem ha n⟩,?_⟩
    rw [Game.play_batch]
    exact play n hn

end Spec
end EH25.SweepCodes
