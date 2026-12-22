module

public import EH26.Aux71Pass
public import EH26.Chain65End

/-! Local certificate chains may have private passes anywhere. Keep the
public schedule separate. This is the semantic induction for repeated
contraction, independent of the parser's present placement restriction. -/

@[expose] public section
namespace EH26.Frame.Aux71
open Std Lean.Grind Trajectory Cert50 Linear Pass62 Chain65
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Cert64 (Step Chain)

inductive Route : {A : Type} → Chain A → Schedule A → Tests → Prop where
  | base {A : Type} (s : Schedule A) (ps : List Step) (T : Tests) :
      Route (build s ps T) s T
  | privateStep {A B : Type} [DecidableEq B] {q : Chain A}
      (C : Syntax60.Cert A B) (aux step : Step) (back : Bool) (k : Nat)
      (p : Det53.Plan A) (r : Recipe A) {width : Nat}
      (gen : Round62.Generated C width)
      (before : Route q C.s (Word53.lower p.source)) :
      Route (.answer (.fixed q aux (sweep C back k) p r C.tests) step C)
        (.play C.s C.l) C.priorTests
  | ordinary {A B : Type} [DecidableEq B] {q : Chain A}
      (C : Syntax60.Cert A B) (step : Step) {width : Nat}
      (gen : Round62.Generated C width)
      (before : Route q C.s (Boundary60.lower C.tests)) :
      Route (.answer q step C) (.play C.s C.l) C.priorTests
  | fixed {A B : Type} {q : Chain A} {s : Schedule A} (step : Step)
      (z : Round A B) (p : Det53.Plan B) (r : Recipe B) (T : Tests)
      (before : Route q s (Word53.lower p.source)) :
      Route (.fixed q step z p r T) (.play s z) T

variable {A M : Type} (U : Ultra Trials) {n : Nat}
    [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
    (hn : 0 < n) (div : Divisible M)

theorem Route.reaches {q : Chain A} {s : Schedule A} {T : Tests}
    (rt : Route q s T) (fine : Fine U) {Q : Prescription A M}
    (ok : Checks U hn div q Q) : Reach U n s T (exactMarks n Q) := by
  induction rt with
  | base s ps T =>
    obtain ⟨hs,ht,link,gen⟩ := builds s ps T
    have h := reach U hn div _ fine ok link gen
    rw [hs,ht] at h
    exact h
  | privateStep C aux step back k p r gen _ ih =>
    cases ok with
    | answer _ _ e v fixed checks values =>
      cases fixed with
      | fixed _ _ _ _ _ b test before verified =>
        exact deterministic U hn div _ C e v back k p r b test fine gen
          (ih before) verified checks values
  | ordinary C step gen _ ih =>
    cases ok with
    | answer _ _ e v before checks values =>
      exact Chain65.answer U hn div _ C e v fine gen (ih before) checks values
  | fixed step z p r T _ ih =>
    cases ok with
    | fixed _ _ _ _ _ b test before verified =>
      exact Chain65.deterministic U hn div _ z p r T b test fine (ih before) verified

end EH26.Frame.Aux71
