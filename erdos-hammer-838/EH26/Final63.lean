module

public import EH26.Final

/-! The weakest decoder obligations for the estimate.

The estimator needs only family-level facts about the executable search:
an accepted description for one option table shows that the family is
marked, and a marked family has some accepted description. Nothing here
asks that an accepted answer sheet is itself the report of a profile.

`Wins a` is the conclusion of the paper's Theorem S for one option table:
the player wins the compiled sweep game in the reals at every length. It
mentions no ultrapower, value group, certificate record or answer sheet. -/

@[expose] public section
namespace EH26.Final63
open Geo.Words.Game Frame.Search57 Trajectory Translate Translate.Script
open EH25.Opt Sweep.Scalar.Field.Uni Tail Cofinal Joint
open R (rat)

/-- Theorem S for one option table, stated in the real field. By
`all_lengths` this is equivalent to winning at every length. -/
def Wins {u : Family} (a : OptionTable u) : Prop :=
  let m := (compile a).machine
  Unbounded m.schedule R (m.Test a)

/-- The reduction of markedness to Theorem S, with the ultrapower
eliminated: a family is marked iff one of its finitely many consistent
option tables wins at every length. -/
theorem marked_iff (u : Family) : Marked u ↔ ∃ a ∈ alternatives u, Wins a := by
  rw [Translate.Script.criterion Assemble.fine u]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c,dense,v,p⟩
    exact (Assemble.fine.criterion ((compile a).machine.checklist a) dense).mpr ⟨v,p⟩
  · intro w
    obtain ⟨c,dense⟩ := Index.colored (compile a).machine.schedule
    exact ⟨c,dense,(Assemble.fine.criterion ((compile a).machine.checklist a) dense).mp w⟩

/-- A winning table always has an answer sheet in the proposal list.
A parser may therefore ignore the answer sheet altogether. -/
theorem exists_sheet {u : Family} {a : OptionTable u} (mem : a ∈ alternatives u)
    (w : Wins a) : ∃ xs, (a,xs) ∈ proposals u := by
  have marked : Marked u := (marked_iff u).mpr ⟨a,mem,w⟩
  -- Route through the realized sheets of the fine model.
  letI : Inhabited (Move u R) := ⟨fun _ _ => 0⟩
  have admits : (compile a).admits a Assemble.model := by
    obtain ⟨c,dense⟩ := Index.colored (compile a).machine.schedule
    exact ⟨c,dense,(Assemble.fine.criterion ((compile a).machine.checklist a) dense).mp w⟩
  have spec : (spec u).sweepWin (nodes u) a :=
    (in_model Assemble.fine (rendering u) (nodes u) a).mpr
      ((admits_iff Assemble.fine a).mp admits)
  obtain ⟨c,h,t,_,ok⟩ := (sheets_iff Assemble.fine a).mpr spec
  exact ⟨_,(proposals_iff _ _).mpr ⟨mem,ok⟩⟩

variable {B : Type} (parse : Parser B)

/-- The stream evaluated by `Run60.estimate`. -/
abbrev yes : Test := Assemble.yes (Decoder.decode parse)

theorem seen_iff (u : Family) :
    Seen (yes parse) u ↔ ∃ q ∈ proposals u, Final.Accepts parse q :=
  Frame.Search57.seen_iff parse u

/-! ## Three levels of decoder obligations -/

/-- Theorem S soundness for the search: an accepted description for a
proposal proves that its option table wins at every length. -/
def TableSound := ∀ u, ∀ q ∈ proposals u, Final.Accepts parse q → Wins q.1

/-- Theorem S completeness for the search: a winning table has some
accepted proposal. -/
def TableComplete := ∀ u, ∀ a ∈ alternatives u, Wins a →
  ∃ q ∈ proposals u, Final.Accepts parse q

def FamilySound := ∀ u, ∀ q ∈ proposals u, Final.Accepts parse q → Marked u
def FamilyComplete := ∀ u, Marked u → ∃ q ∈ proposals u, Final.Accepts parse q

variable {parse}

theorem TableSound.family (h : TableSound parse) : FamilySound parse :=
  fun u q hq ok => (marked_iff u).mpr ⟨q.1,((proposals_iff q.1 q.2).mp hq).1,h u q hq ok⟩

theorem TableComplete.family (h : TableComplete parse) : FamilyComplete parse := by
  intro u m
  obtain ⟨a,ha,w⟩ := (marked_iff u).mp m
  exact h u a ha w

/-- Only screened families need soundness. -/
theorem FamilySound.screened (h : FamilySound parse) : Cofinal.Sound (yes parse) := by
  intro a found
  obtain ⟨q,hq,ok⟩ := (seen_iff parse a).mp found.2
  exact h a q hq ok

/-- Only marked competitive screened families at cofinally many sizes
need completeness. -/
theorem FamilyComplete.frequent (h : FamilyComplete parse) : Frequent (yes parse) :=
  fun N => ⟨N,Nat.le_refl _,fun a _ m _ => (seen_iff parse a).mpr (h a m)⟩

/-! ## Older obligations imply the new ones -/

theorem of_closes {G : Type} [Lean.Grind.IntModule G] [LT G] {U : Ultra Trials}
    (h : Final.Closes parse G U) : TableSound parse := by
  intro u q hq ok k
  obtain ⟨n,hn,e⟩ := h u q hq ok k
  exact ⟨n,hn,Frame.Pass62.real ((compile q.1).machine.checklist q.1) e⟩

/-! ## The estimate from the weakest hypotheses -/

variable (parse) (sound : Cofinal.Sound (yes parse)) (frequent : Frequent (yes parse))

def approximate := Joint.estimate (yes parse) (Joint.of_frequent frequent)

include sound in
theorem accurate (k : Nat) :
    rat (approximate parse frequent k) - rat (unitAt k)/2 < Joint.coefficient ∧
    Joint.coefficient < rat (approximate parse frequent k) + rat (unitAt k)/2 :=
  Joint.accurate (yes parse) (Joint.of_frequent frequent) Later.lift sound k

/-- The budgeted executable evaluator returns only the approximant and
returns it for every sufficiently large budget. -/
theorem runs (k : Nat) :
    Run60.Runs (Run60.estimate parse k) (approximate parse frequent k) :=
  Run60.Runs.bind (g:=fun b _ => some (mid b))
    (Run60.run_runs (yes parse) (Joint.of_frequent frequent) (bits (unitAt k)))
    (Run60.pureRuns _)

include sound frequent in
theorem certified (k : Nat) :
    ∃ z, Run60.Runs (Run60.estimate parse k) z ∧
      rat z - rat (unitAt k)/2 < Joint.coefficient ∧
      Joint.coefficient < rat z + rat (unitAt k)/2 :=
  ⟨_,runs parse frequent k,accurate parse sound frequent k⟩

end EH26.Final63
