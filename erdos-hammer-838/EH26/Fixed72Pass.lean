module

public import EH26.Fixed72Layout

/-! One fixed batch part carries its complete truth program and the
race clauses for all local patterns. -/

@[expose] public section
namespace EH26.Frame.Fixed72
open Std Trajectory Cert50 Describe60 Pass62 Linear
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
open Fixed70 (front)
set_option maxHeartbeats 3000000
set_option quotPrecheck false
variable {A B : Type} [DecidableEq B] {a n : Nat}
  (O : Sweep.Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid O)
  (s : Schedule A) (z : Round A B) (ans : Cert64.Answer)
  (p : Cert64.Step) (T : Tests)
  (b : Cert64.Base) (l : Block b.rows b.cols)
  (u : Truth67.Menu B a)
local notation "D" => Table66.raw s z ans p T
local notation "C" => front D
local notation "F" => Fixed67.compile s z ans p T
local notation "M" => Formal Nat R

def part : Batch69.Part b.alphabet :=
  ⟨[Race71.scalar O l u D],[job O z b l u (Fixed67.plan D)]⟩

def localOK (prev : Cert64.Chain A) :=
  Fixed67.checked s z ans p T && decide (z.new.length ≤ b.alphabet) &&
  Fixed70.shape D u && Marks68.check C u prev

variable (x : b.pattern.Data) (h : Independent x l)
  {U : Ultra Trials} {hn : 0 < n} {div : Divisible M}
  {q : Cert64.Chain A}
  {P : Chain65.Prescription A M}
  {ts : List Cert64.Step} {endTests : Tests} {parts : List (Batch69.Part b.alphabet)}
local notation "es" => entries O D l x h u n

include ord in
theorem deterministic
    (made : Support71.Local q) (before : Chain65.Checks U hn div q P)
    (ok : localOK s z ans p T b u q = true)
    (acc : (Batch69.batch b ts endTests parts).description.Accepts x)
    (included : part O s z ans p T b l u ∈ parts) (mem : l ∈ b.lists)
    (initial : ∀ old, Cert50.nonzero (Order71.marks O l x h u (C).tests z.back n (seed C n old)) =
      Cert50.nonzero (P (Chain65.word n old))) :
    Chain65.Deterministic U (n:=n) P z ((F).plan z) ((F).recipe z p) T es (Fixed67.siteTest D) := by
  simp only [localOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨checked,size⟩,shapeOK⟩,signs⟩ := ok
  have one := Batch69.one b ts endTests x acc _ included ts endTests
  have race := (Test69.checked b (part O s z ans p T b l u).clauses x one.1).2
    (Race71.scalar O l u D) List.mem_cons_self
  have sup : Race69.Supported D := by
    intro cs miss
    change cs.length ∉ T.map Prod.fst at miss
    change (Lead52.termsAt T cs.length).map _ = []
    rw [Marks68.absent T _ miss,List.map_nil]
  apply Fixed67.deterministic s z ans p T U checked
  · exact fun old => template O ord D l x h u old shapeOK sup race
  · intro old
    have rep := report O D l x h u old P made before signs (initial old)
    apply (Iff.mpr (congrArg (Word53.word (Fixed67.plan D).source) rep).to_iff)
    exact validate O ord z (Test69.attach b (part O s z ans p T b l u).clauses) l u (Fixed67.plan D)
      x ts endTests _ size one List.mem_cons_self mem _

end EH26.Frame.Fixed72
