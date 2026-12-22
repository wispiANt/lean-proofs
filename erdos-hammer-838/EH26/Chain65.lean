module

public import EH26.Cert64Compile
public import EH26.Final63
public import EH26.Incoming64

/-! Composition with physical-word prescriptions. Each recipe computes its own
outgoing prescription. At an answered round the old physical word can be
recovered from the new one even when visits are in reverse order. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Chain65
open Std Lean.Grind Trajectory Cert50 Linear Pass62
open Cert64 (Chain)
open scoped Classical

variable {A B M : Type} (U : Ultra Trials) {n : Nat} (hn : 0 < n)
  [IntModule M] [LE M] [LT M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
  (div : Divisible M)

abbrev Prescription (A M : Type) := List A → Marks M

def word (n : Nat) (a : Nat → A) := (List.range n).map a
def exactMarks (n : Nat) (P : Prescription A M) (a : Nat → A) (ms : Marks M) :=
  ms = P (word n a)

def next (n : Nat) (r : Recipe B) (e : List B → Entries M) : Prescription B M :=
  fun bs => let b := e bs
            (r.back div ⟨b.common,bs.zip ((sites n).map b.site),[]⟩).tests

theorem next_eq (r : Recipe B) (e : List B → Entries M) (a : Nat → B)
    (ms : Marks M) :
    next div n r e (word n a) =
    (r.back div (Value55.template (a ∘ ix) (sites n) (e (word n a)) ms)).tests := by
  have eq : word n a = (sites n).map (a ∘ ix) := by
    rw [← List.map_map,positions]; rfl
  unfold next
  rw [eq]
  dsimp only
  rw [List.zip_map']
  rfl

variable (P : Prescription A M) (C : Syntax60.Cert A B)
  (e : List A → List B → Entries M) (v : List A → List B → List M)

def data (n : Nat) (a : Nat → A) : WordData B M where
  entries f := e (word n a) (word n (f ∘ pos C.l.back n))
  marks f := Symbols62.mark (Incoming64.signs C n P f)
    (v (word n a) (word n (f ∘ pos C.l.back n)))

def afterAnswer (n : Nat) : Prescription B M :=
  next div n C.recipe (fun bs => e (bs.map C.l.prior) bs)

theorem output_eq (a : Nat → A) (f : Nat → B) (h : Replies C (n:=n) a f) :
    output C (n:=n) (data P C e v n a) div f =
      afterAnswer div C e n (word n (f ∘ pos C.l.back n)) := by
  have hprev : (word n (f ∘ pos C.l.back n)).map C.l.prior = word n a := by
    rw [word,List.map_map]
    exact Incoming64.recover C n h
  unfold afterAnswer
  rw [next_eq div _ _ _ ((data P C e v n a).marks f)]
  rw [hprev]
  rfl

theorem replace {G : Type} [IntModule G] [LT G] [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
    {s : Schedule A} {T : Tests}
    (h : Reach U n s T (Boundary63.Prescribed G (fun a => P (word n a)))) :
    Reach U n s T (exactMarks n P) := by
  apply Wins.weaken h
  rintro r t ⟨a,ms,m,inj,color,typed,eq⟩
  exact ⟨a,_,rfl,inj,color,typed,Boundary63.trans eq m⟩

theorem answer (fine : Fine U) {w : Nat} (gen : Round62.Generated C w)
    (prev : Reach U n C.s (Boundary60.lower C.tests) (exactMarks n P))
    (checks : ∀ a, Checked C U hn a (data P C e v n a))
    (seedValues : ∀ a, v (word n a) (word n (seed C n a ∘ pos C.l.back n)) =
        Cert50.nonzero (P (word n a))) :
    Reach U n (.play C.s C.l) C.priorTests (exactMarks n (afterAnswer div C e n)) := by
  apply Round62.sweep C U hn fine.tall div gen prev
  intro a ms hm
  change ms = _ at hm
  subst ms
  exact ⟨_,checks a,Incoming64.seedAgree C n P a _ (seedValues a),
    fun f h => output_eq div P C e v a f h⟩

variable (l : Round A B) (p : Det53.Plan B) (r : Recipe B) (T : Tests)
  (b : List B → Entries M) (test : B → Valued.Formula)

def paint (a : Nat → A) := l.extend ∘ a ∘ ix

structure Deterministic : Prop where
  unique : ∀ x, x = l.extend (l.prior x)
  listed : ∀ x, (x,l.width,test x) ∈ p.sites
  wordOK : ∀ a, Word53.word p.source
    (Value55.template (paint l a) (sites n) (b (word n (l.extend ∘ a))) (P (word n a))).report
  restores : ∀ a, Restores U l p r T (n:=n) (paint l a) (b (word n (l.extend ∘ a)))
    (P (word n a)) test

include hn in
theorem deterministic {s : Schedule A} (fine : Fine U)
    (prev : Reach U n s (Word53.lower p.source) (exactMarks n P))
    (ok : Deterministic U (n:=n) P l p r T b test) :
    Reach U n (.play s l) T (exactMarks n (next div n r b)) := by
  apply Pass62.fixed U l p r T fine hn div prev
  intro a ms hm
  change ms = _ at hm
  subst ms
  refine ⟨_,_,_,ok.wordOK a,?_,fun _ _ => ok.listed _,ok.restores a,?_⟩
  · intro x _ c hc
    rw [← hc]
    exact ok.unique c
  exact (next_eq div r b (l.extend ∘ a) _).symm

def Generated : {L : Type} → Chain L → Prop
  | _, .start _ => True
  | _, .answer prev _ c => Generated prev ∧ ∃ w, Round62.Generated c w
  | _, .fixed prev _ _ _ _ _ => Generated prev

/-- Only local checks. No reachability or winning assumptions occur here. -/
inductive Checks (U : Ultra Trials) (hn : 0 < n) (div : Divisible M) :
    {L : Type} → Chain L → Prescription L M → Prop where
  | start (T : Tests) (P : Prescription Unit M)
      (zero : Boundary60.Agree (zeroMarks U n T) (P (word n fun _ => ()))) :
      Checks U hn div (.start T) P
  | answer {A B : Type} {prev : Chain A} {P : Prescription A M} (step : Cert64.Step)
      (C : Syntax60.Cert A B) (e : List A → List B → Entries M) (v : List A → List B → List M)
      (before : Checks U hn div prev P)
      (checked : ∀ a, Checked C U hn a (data P C e v n a))
      (values : ∀ a, v (word n a) (word n (seed C n a ∘ pos C.l.back n)) =
        Cert50.nonzero (P (word n a))) :
      Checks U hn div (.answer prev step C) (afterAnswer div C e n)
  | fixed {A B : Type} {prev : Chain A} {P : Prescription A M} (step : Cert64.Step)
      (l : Round A B) (p : Det53.Plan B) (r : Recipe B) (T : Tests)
      (b : List B → Entries M) (test : B → Valued.Formula)
      (before : Checks U hn div prev P)
      (ok : Deterministic U (n:=n) P l p r T b test) :
      Checks U hn div (.fixed prev step l p r T) (next div n r b)

theorem reach {c : Chain A} (fine : Fine U) (ok : Checks U hn div c P)
    (linked : c.linked) (gen : Generated c) :
    Reach U n c.schedule c.tests (exactMarks n P) := by
  induction ok with
  | start T Q zero =>
    exact replace U Q (Boundary63.initial U T (fun a => Q (word n a)) zero)
  | answer step C e v _ checked values ih =>
    obtain ⟨link,hs,ht⟩ := linked
    obtain ⟨g,w,h⟩ := gen
    have prev := ih link g
    rw [hs,ht] at prev
    simp only [Chain.schedule,Chain.tests,hs]
    exact answer U hn div _ C e v fine h prev checked values
  | fixed step l p r T b test _ ok ih =>
    obtain ⟨link,ht⟩ := linked
    have prev := ih link gen
    rw [ht] at prev
    exact deterministic U hn div _ l p r T b test fine prev ok

end EH26.Frame.Chain65
