module

public import EH26.Fixed72Advance
public import EH26.Pair72

/-! Propagate the same public schedule, local support and prescription
invariant through the paired pass without requiring a public build
equality for the preceding chain. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Pair72
open Std Trajectory Cert50 Cert64 Run70 Test69 Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 4500000
variable {a : Nat} {A B : Type} [DecidableEq A] [DecidableEq B]
  (O : Sweep.Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid O)
  (b : Base) (l : Block b.rows b.cols)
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
local notation "M" => Formal Nat R

include ord in
theorem advance (built : push O b l s z v ans T back k w d prev = some out)
    (x : b.pattern.Data) (h : Independent x l) (mem : l ∈ b.lists)
    (U : Ultra Trials) (div : Linear.Divisible M) (n : Nat) (hn : 0 < n)
    (ts : List Step) (V : Tests)
    (acc : (Batch69.batch b ts V out.parts).description.Accepts x)
    (rt : Aux71.Route prev.top.chain s (lower s z v ans T back k w d))
    (sup : Support71.Local prev.top.chain)
    (before : Chain65.Checks U hn div prev.top.chain (Run71.prescription O b l x h div n prev.top)) :
    Aux71.Route out.top.chain (.play s z) T ∧ Support71.Local out.top.chain ∧
      Chain65.Checks U hn div out.top.chain (Run71.prescription O b l x h div n out.top) := by
  unfold push at built
  split at built
  · rename_i ok
    cases Option.some.inj built
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨fixed,edgeOK⟩,flags⟩,seedOK⟩ := ok
    have det := Fixed72.advance O ord s W d w.step (C).tests b l u x h prev.top sup before
      fixed acc (List.mem_cons_of_mem _ List.mem_cons_self) mem edgeOK
    have localAcc := Batch71.generated O s z ans v.step T b l rows os ts V x acc List.mem_cons_self
    have edge2 := Fixed72.afterFixed O ord s W d w.step (C).tests b l u x h C
      (Slots68.menu C (code z) rows os) n div seedOK
    have partsOK := flags
    simp only [Pass69.localOK,Bool.and_eq_true] at partsOK
    have eq := Table66.pass_eq s z ans v.step T ((Table66.checked_iff ..).mp partsOK.1.1.1).1
    have checked := Generated71.answer O ord s z ans v.step T b l ts V [] rows os U hn x mem _
      h div det (Support71.fixed prev.top.chain s W d w.step (C).tests) flags localAcc
      (by rw [← eq]; exact edge2)
    rw [← eq] at checked
    refine ⟨?_,?_,checked⟩
    · exact Aux71.Route.privateStep C (Fixed70.emit s W d w.step (C).tests) v.step back k
        (Fixed67.plan D) (D).recipe (Table66.generated _ _ _ _ _ partsOK.1.1.1) rt
    · have loc := Support71.answer q s z v.step ans T
      rw [← eq] at loc
      exact loc
  · contradiction

end EH26.Frame.Pair72
