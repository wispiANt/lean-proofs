module

public import EH26.Edge72
public import EH26.Fixed72Chain

/-! Connect the ordered fixed pass to either form of predecessor using
only its last recipe and the finite edge check. -/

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
local notation "M" => Formal Nat R

noncomputable section
variable (x : b.pattern.Data) (h : Independent x l)
  {U : Ultra Trials} {hn : 0 < n} {div : Divisible M}
  {ts : List Cert64.Step} {endTests : Tests} {parts : List (Batch69.Part b.alphabet)}
local notation "es" => entries O D l x h u n

variable [DecidableEq A] (top : Run70.Top a A)

include ord in
theorem advance (made : Support71.Local top.chain)
    (before : Chain65.Checks U hn div top.chain (Run71.prescription O b l x h div n top))
    (ok : localOK s z ans p T b u top.chain = true)
    (acc : (Batch69.batch b ts endTests parts).description.Accepts x)
    (included : part O s z ans p T b l u ∈ parts) (mem : l ∈ b.lists)
    (edge : Run70.edge l u top C = true) :
    Chain65.Checks U hn div (push s z ans p T top.chain) (Chain65.next div n (D).recipe es) := by
  apply chain O ord s z ans p T b l u x h made before ok acc included mem
  cases top with
  | start T0 =>
    simp only [Run70.Top.chain,Run71.prescription,Run70.edge] at ok edge ⊢
    simp only [localOK,Bool.and_eq_true] at ok
    exact Seed71.initial O l x h u T0 n _ edge ok.2
  | answer prev step cert decode code rows obs =>
    simp only [Run70.Top.chain,Run71.prescription,Run70.edge] at made edge ⊢
    exact Seed71.afterAnswer O ord _ cert l x h u decode code rows obs div made edge

end
end EH26.Frame.Fixed72
