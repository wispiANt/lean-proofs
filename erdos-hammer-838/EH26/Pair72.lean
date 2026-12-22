module

public import EH26.Aux71Route
public import EH26.Fixed72Pass
public import EH26.Last70
public import EH26.Run71

/-! One private sweep immediately before an answer. The old tests are
lowered through the private plan. Its batch part and the answer part
share the symbol order, and both edges check their own seed. -/

@[expose] public section
namespace EH26.Frame.Pair72
open Trajectory Cert50 Cert64 Run70 Test69
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
set_option quotPrecheck false
set_option maxHeartbeats 3000000
variable {a : Nat} {A B : Type} [DecidableEq A] [DecidableEq B]
  (O : Sweep.Pivot.OrderTable (Order69.Label a)) (b : Base) (l : Block b.rows b.cols)
  (s : Schedule A) (z : Round A B) (v : Input a) (ans : Answer) (T : Tests)
  (back : Bool) (k : Nat) (w : Input a) (d : Answer)
  (prev : Output b.alphabet a A) (out : Output b.alphabet a B)
local notation "C" => Table66.pass s z ans v.step T
local notation "W" => Aux71.sweep C back k
local notation "D" => Table66.raw s W d w.step (C).tests
local notation "u" => Last70.menu W w
local notation "rows" => v.rows z.new.length
local notation "os" => v.obs z
local notation "q" => Fixed70.push s W d w.step (C).tests prev.top.chain

def lower := Word53.lower (Fixed67.plan D).source

def push : Option (Output b.alphabet a B) :=
  if Fixed72.localOK s W d w.step (C).tests b u prev.top.chain &&
      edge l u prev.top (Fixed70.front D) &&
      Pass69.localOK s z ans v.step T b rows os C q &&
      Seed69.checkRows C l (Slots68.menu C (code z) rows os) u (D).recipe
        ((C).tests.map Prod.fst) then
    some ⟨.answer q v.step C (decode z) (code z) rows os,
      Batch71.part O s z ans v.step T b l rows os ::
      Fixed72.part O s W d w.step (C).tests b l u :: prev.parts⟩
  else none

variable (built : push O b l s z v ans T back k w d prev = some out)

include built in
theorem subset : prev.parts ⊆ out.parts := by
  unfold push at built
  split at built
  · cases Option.some.inj built
    exact fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  · contradiction

include built in
theorem signs (cs : List B) :
    Chain65.finalSigns out.top.chain cs =
      ((Table65.raw s z ans v.step T).recipe.table cs).map Prod.fst := by
  unfold push at built
  split at built
  · rename_i flags
    cases Option.some.inj built
    simp only [Pass69.localOK,Bool.and_eq_true] at flags
    have eq := Table66.pass_eq s z ans v.step T
      ((Table66.checked_iff ..).mp flags.1.2.1.1.1).1
    change ((C).recipe.table cs).map Prod.fst = _
    rw [eq]
    rfl
  · contradiction

end EH26.Frame.Pair72
