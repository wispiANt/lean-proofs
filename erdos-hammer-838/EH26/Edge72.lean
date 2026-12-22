module

public import EH26.Run71Edge

/-! Advance an ordered answer using only the support of the preceding
recipe. Private deterministic passes can change the underlying chain
without changing the public schedule or the next edge check. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Edge72
open Run71 (prescription)
open Run70 Std Trajectory Cert50 Cert64 Test69 Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
variable {a n : Nat} {A B : Type} (O : Sweep.Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid O) (b : Base) (l : Block b.rows b.cols)
  (x : b.pattern.Data) (h : Independent x l)
  (div : Linear.Divisible (Formal Nat R))

variable [da : DecidableEq A] [db : DecidableEq B]
  (U : Ultra Trials) (hn : 0 < n) (mem : l ∈ b.lists)
  (s : Schedule A) (z : Round A B) (v : Input a) (ans : Answer) (T : Tests)
  (top : Top a A) (ts : List Step) (V : Tests)
local notation "C" => Table65.pass s z ans v.step T
local notation "D" => Table66.pass s z ans v.step T
local notation "rowsY" => Input.rows v z.new.length
local notation "obsY" => Input.obs v z
local notation "state" => Top.answer (Top.chain top) v.step C (decode z) (code z) rowsY obsY

include ord mem in
theorem advance (made : Support71.Local top.chain)
    (before : Chain65.Checks U hn div top.chain (prescription O b l x h div n top))
    (ok : Pass69.localOK s z ans v.step T b rowsY obsY D top.chain = true)
    (seed : edge l (Slots68.menu D (code z) rowsY obsY) top D = true)
    (acc : (Generated71.record O s z ans v.step T b l ts V [] rowsY obsY).description.Accepts x) :
    Chain65.Checks U hn div (state).chain (prescription O b l x h div n state) := by
  cases top with
  | start T0 =>
    simp only [Top.chain,prescription,edge] at before ok made seed ⊢
    have parts := ok
    simp only [Pass69.localOK,Bool.and_eq_true] at parts
    have eq := Table66.pass_eq s z ans v.step T ((Table66.checked_iff _ _ _ _ _).mp parts.1.1.1).1
    rw [eq] at seed parts
    exact Generated71.answer O ord s z ans v.step T b l ts V [] (v.rows z.new.length) (v.obs z)
      U hn x mem _ h div before
      made ok acc
      (Seed71.initial O l x h _ T0 n _ seed parts.2)
  | answer prev p c decodeY encodeY rows obs =>
    simp only [Top.chain,prescription,edge] at before ok made seed ⊢
    exact Generated71.adjacent O ord s z ans v.step T b l ts V [] rowsY obsY U hn x mem h
      c decodeY encodeY rows obs div (prev:=prev) (p:=p) before
      made ok acc seed

end EH26.Frame.Edge72
