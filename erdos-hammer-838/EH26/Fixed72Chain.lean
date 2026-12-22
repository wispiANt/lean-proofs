module

public import EH26.Fixed72Pass

/-! The deterministic pass keeps the original fixed chain constructor.
Its ordered entries also supply the values checked by the next seed edge. -/

@[expose] public section
namespace EH26.Frame.Fixed72
open Fixed70 (front push)
open Std Trajectory Cert50 Describe60 Pass62 Linear
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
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

noncomputable section
variable (x : b.pattern.Data) (h : Independent x l)
  {U : Ultra Trials} {hn : 0 < n} {div : Divisible M}
  {q : Cert64.Chain A}
  {P : Chain65.Prescription A M}
  {ts : List Cert64.Step} {endTests : Tests} {parts : List (Batch69.Part b.alphabet)}
local notation "es" => entries O D l x h u n

include ord in
theorem chain
    (made : Support71.Local q) (before : Chain65.Checks U hn div q P)
    (ok : localOK s z ans p T b u q = true)
    (acc : (Batch69.batch b ts endTests parts).description.Accepts x)
    (included : part O s z ans p T b l u ∈ parts) (mem : l ∈ b.lists)
    (initial : ∀ old, Cert50.nonzero (Order71.marks O l x h u (C).tests z.back n (seed C n old)) =
      Cert50.nonzero (P (Chain65.word n old))) :
    Chain65.Checks U hn div (push s z ans p T q) (Chain65.next div n (D).recipe es) := by
  have det := deterministic O ord s z ans p T b l u x h made before ok acc included mem initial
  have eq : (F).plan z = Fixed67.plan D := Fixed67.plan_eq D
  rw [eq,Fixed67.recipe_eq] at det
  exact .fixed _ _ _ _ _ _ _ before det

variable {Y : Type} [DecidableEq Y] (E : Syntax60.Cert B Y) (v : Truth67.Menu Y a)

include ord in
theorem afterFixed (n : Nat) (div : Divisible M)
    (ok : Seed69.checkRows E l v u (D).recipe (T.map Prod.fst) = true)
    (old : Nat → B) :
    Cert50.nonzero (Order71.marks O l x h v E.tests E.l.back n (seed E n old)) =
    Cert50.nonzero (Chain65.next div n (D).recipe (entries O D l x h u n) (Chain65.word n old)) := by
  have bound (cs : List B) (miss : cs.length ∉ T.map Prod.fst) : (D).recipe.table cs = [] := by
    change (Lead52.termsAt T cs.length).map _ = []
    rw [Marks68.absent _ _ miss,List.map_nil]
  exact Seed71.nextValues O ord E l x h v u (D).recipe div old _ bound ok (entries O D l x h u n) rfl
    (fun i => by simp [entries,Chain65.word,i.isLt,Seed71.point])

end
end EH26.Frame.Fixed72
