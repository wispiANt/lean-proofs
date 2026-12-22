module

public import EH26.Chain65

/-! Insert a private auxiliary tape before an answer. Only the answer
updates the game schedule. The auxiliary row is available to the
normalization and matching checks, then disappears. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Aux71
open Std Lean.Grind Trajectory Cert50 Linear Pass62 Chain65
open Sweep.Scalar Sweep.Scalar.Field.Uni
set_option linter.unusedSectionVars false
variable {A B M : Type} [DecidableEq B] (U : Ultra Trials) {n : Nat}
    [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
    (hn : 0 < n) (div : Divisible M) (P Q : Prescription A M) (C : Syntax60.Cert A B)
    (e : List A → List B → Entries M) (v : List A → List B → List M)

local notation "K" => Scalar U

def Prepared (a : Nat → A) (u : Nat → Tape K) : Prop :=
  ∃ t : Index → Tape K, (∀ x ∈ sites n, Trajectory.tail (t x) = u (ix x)) ∧
    Boundary60.Agree ((parts (sites n)).flatMap (Value55.actual (valuation U) C.tests t))
      (Q (word n a))

theorem seedTransport (a : Nat → A) (u : Nat → Tape K)
    (ready : Prepared U (n:=n) Q C a u)
    (values : v (word n a) (word n (seed C n a ∘ pos C.l.back n)) =
        Cert50.nonzero (Q (word n a))) :
    ∃ t : Index → Tape K, (∀ x ∈ sites n, Trajectory.tail (t x) = u (ix x)) ∧
      Boundary60.Agree ((parts (sites n)).flatMap (Value55.actual (valuation U) C.tests t))
        ((data Q C e v n a).marks (seed C n a)) := by
  obtain ⟨t,eq,link⟩ := ready
  exact ⟨t,eq,Boundary63.trans link (Incoming64.seedAgree C n Q a _ values)⟩

private theorem via (fine : Fine U) {width : Nat} (gen : Round62.Generated C width)
    {L : Tests} (prev : Reach U n C.s L (exactMarks n P))
    (checks : ∀ a, Checked C U hn a (data Q C e v n a))
    (values : ∀ a, v (word n a) (word n (seed C n a ∘ pos C.l.back n)) =
        Cert50.nonzero (Q (word n a)))
    (prepare : ∀ a r u, Boundary60.State U C.s L (sites n) ix (a ∘ ix)
        (P (word n a)) r u → Prepared U (n:=n) Q C a u) :
    Reach U n (.play C.s C.l) C.priorTests (exactMarks n (afterAnswer div C e n)) := by
  unfold Reach at *
  rw [Wins]
  apply prev.weaken
  rintro r u ⟨a,ms,hm,state⟩
  change ms = _ at hm
  subst ms
  obtain ⟨t,eq,matchSeed⟩ := seedTransport U Q C e v a u (prepare a r u state) (values a)
  obtain ⟨pol,play⟩ := advance C U hn a (data Q C e v n a) div fine.tall gen.1
    (checks a) (Round62.decode C U hn a _ gen.2 (checks a)) r u t
    state.2.1 state.2.2.1 eq matchSeed
  refine ⟨pol,fun ts played => ?_⟩
  obtain ⟨f,ok,out⟩ := play ts played
  exact ⟨_,_,output_eq div Q C e v a f ok,out⟩

/-- Auxiliary records carry exactly the old letter. Consequently the
private deterministic pass needs no answers from the actual game. -/
def sweep (back : Bool) (width : Nat) : Round A A where
  old := C.l.old
  new := C.l.old
  allA := C.l.allA
  allB := C.l.allA
  prior := id
  extend := id
  legal _ := rfl
  dummy := C.l.prior C.l.dummy
  back := back
  width := width

private theorem run (l : Round A A) (r : Nat → A) (pol : l.Policy K)
    (is : List Nat) (h : l.Trace K) :
    ∃ ts, (l.field r pol).Played h is ts := by
  induction is generalizing h with
  | nil => exact ⟨[],.done _⟩
  | cons i is ih =>
    obtain ⟨ts,played⟩ := ih ((l.field r pol).next h i (l.extend (r i)))
    exact ⟨_,.visit (l.legal _) played⟩

variable (back : Bool) (k : Nat) (p : Det53.Plan A) (recipe : Recipe A)
    (b : List A → Entries M) (test : A → Valued.Formula)
local notation "W" => sweep C back k
local notation "L" => Word53.lower p.source
local notation "outgoing" => next div n recipe b

include hn in
theorem fixedTape (fine : Fine U)
    (ok : Deterministic U (n:=n) P W p recipe C.tests b test)
    (a r : Nat → A) (u : Nat → Tape K)
    (state : Boundary60.State U C.s L (sites n) ix (a ∘ ix) (P (word n a)) r u) :
    ∃ z : Nat → Vec K k,
      let t := fun x => Trajectory.push (pad (z (ix x))) (u (ix x))
      (∀ x, Trajectory.tail (t x) = u (ix x)) ∧
      Boundary60.Agree ((parts (sites n)).flatMap (Value55.actual (valuation U) C.tests t))
        (outgoing (word n a)) := by
  have fixed := Boundary60.fixed U C.s W r u ix (sites n) (a ∘ ix) (paint W a)
    p (b (word n a)) (P (word n a)) div recipe C.tests fine.tall state (by simpa using hn)
    (ok.wordOK a) (fun _ _ _ eq => eq) test (fun _ _ => ok.listed _) (ok.restores a u)
  obtain ⟨pol,play⟩ := fixed.play fine
  obtain ⟨ts,played⟩ := run U W r pol _ pol.start
  have actual := (play ts played).2.2.2
  refine ⟨(W).moves ts,fun _ => rfl,?_⟩
  rw [next_eq div recipe b a (P (word n a))]
  exact actual

theorem deterministic (fine : Fine U) {width : Nat} (gen : Round62.Generated C width)
    (prev : Reach U n C.s L (exactMarks n P))
    (ok : Deterministic U (n:=n) P W p recipe C.tests b test)
    (checks : ∀ a, Checked C U hn a (data outgoing C e v n a))
    (values : ∀ a, v (word n a) (word n (seed C n a ∘ pos C.l.back n)) =
        Cert50.nonzero (outgoing (word n a))) :
    Reach U n (.play C.s C.l) C.priorTests (exactMarks n (afterAnswer div C e n)) := by
  apply via U hn div P outgoing C e v fine gen prev checks values
  intro a r u state
  obtain ⟨z,eq,link⟩ := fixedTape U hn div P C back k p recipe b test fine ok a r u state
  exact ⟨_,fun x _ => eq x,link⟩

end EH26.Frame.Aux71
