module

public import EH26.Join71
public import EH26.Order71Marks
public import EH26.Support71

/-! Use one physical order for the truth job, marks, slot evaluation and races.
The pivot order is connected to this order by the fit premise. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Answer71
open Linear Std Lean.Grind Trajectory Cert50 Syntax60 Describe60 Pass62 Symbols61
open Sweep Sweep.Flags Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Chain65 (Prescription word)
open scoped Classical
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {A B D : Type} [DecidableEq B] [DecidableEq D] {n k d a c r : Nat}
  (q : Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid q)
  (C : Cert A B) (U : Ultra Trials) (hn : 0 < n)
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (P : Prescription A (Formal Nat R))
  (decode : Fin c → B) (code : B → Fin c)
  (rows : Slots68.Rows c a)
  (observations : List (List B × Term × Field.Sign × Truth67.Expr a))
  (m : Pivot57.Menu c r D (Fin a ⊕ Fin a) (Fin l.length))
  (legal : Fin c → Fin c → Bool) (o : Pivot.OrderTable (Fin a ⊕ Fin a))

local notation "u" => Slots68.menu C code rows observations
local notation "obs" => Marks68.observe l u C.tests C.l.back decode n
local notation "b" => Slots68.blocks l n C.l.back rows obs
local notation "t" => Fit70.keysFor C.l.back q n
local notation "β" => basis x l h
local notation "pr" => Order71.pre q l x h n C code rows
local notation "es" => Chain68.entries C pr t b β code
local notation "vs" => Chain68.values C m t b β code

include ord in
theorem extend (div : Divisible (Formal Nat R)) {prev : Cert64.Chain A} (step : Cert64.Step)
    (before : Chain65.Checks U hn div prev P)
    (inverse : ∀ y, decode (code y) = y)
    (dir : m.back = C.l.back)
    (compat : ∀ y z, C.l.prior y = C.l.prior z → legal (code y) (code z) = true)
    (shape : Slots68.Shape C code rows)
    (fit : Fits m t (β).directions o n)
    (matched : Pivot67.Matches legal m t b n)
    (passed : Pivot.test m.table m.cat (β).directions o r = true)
    (names : ∀ cs, C.names cs = Lead52.termsAt C.priorTests cs.length)
    (made : Support71.Local prev)
    (signCheck : Marks68.check C u prev = true)
    (initial : ∀ old, Cert50.nonzero ((Order71.marks q l x h u C.tests C.l.back n (seed C n old))) =
      Cert50.nonzero (P (word n old)))
    (races : ∀ f : Nat → B, Race68.holds x (Race71.allTests (n:=n) q l u
      (fun i => f (pos C.l.back n i.val)) C.races))
    (valid : ∀ f, Rank54.word C.tests C.program
      (Truth70.slate q l x h u (Report68.physical C.l.back n f) C.tests).report) :
    Chain65.Checks U hn div (.answer prev step C) (Chain65.afterAnswer div C es n) := by
  have signs := Support71.signEq C u prev made signCheck before
  refine Chain65.Checks.answer step C es vs before ?_ ?_
  · intro old
    let w := Chain65.data P C es vs n old
    have common := Order71.common q l x h n C code rows obs observations old
    have localEq := Order71.site q l x h n C code rows obs observations old
    have marks (f : Nat → B) : w.marks f = (Order71.marks q l x h u C.tests C.l.back n f) := by
      change Symbols62.mark _ (vs _ (Chain68.physical C n f)) = _
      rw [Chain68.values_eq]
      exact Order71.mark_eq q C l x h u decode code m b inverse dir rfl P f (signs f)
    exact Chain68.checked C U hn old P pr m t b β code legal compat
      (Order71.sizes q l x h n C code rows obs U hn old shape)
      (fun f => Order71.counts q C l x h u decode code m b inverse dir rfl P f (signs f))
      o fit matched passed names
      (Join71.full q ord C l x h u w (fun f => common f) (fun f => localEq f) marks races valid)
      (Join71.selected q ord C l x h u w (fun f => common f) (fun f => localEq f) races)
  · intro old
    change vs _ (Chain68.physical C n (seed C n old)) = _
    rw [Chain68.values_eq]
    exact (Order71.lower_eq q C l x h u decode code m b inverse dir rfl _).trans (initial old)

end EH26.Frame.Answer71
