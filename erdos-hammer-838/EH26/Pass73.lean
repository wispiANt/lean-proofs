module

public import EH26.Local72
public import EH26.Race71Exact
public import EH26.Word73

/-! Eliminate the decoder's finite checks for a generated branching answer. -/

@[expose] public section
namespace EH26.Frame.Pass73
open Std Trajectory Cert50 Cert64 Describe60 Sweep Sweep.Flags
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum Erdos838.Group
open scoped Pivot
open Test69
set_option quotPrecheck false
set_option maxHeartbeats 4000000
variable {A B D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D] {a c r : Nat}
  (O : Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid O)
  (s : Schedule A) (z : Round A B) (ans : Answer) (p : Step) (T : Tests)
  (b : Base) (l : Block b.rows b.cols) (x : b.pattern.Data) (h : Independent x l)
  (rows : Slots68.Rows z.new.length a)
  (os : List (List B × Term × Field.Sign × Truth67.Expr a))

include ord in
theorem pivot (back : Bool) (m : Pivot57.Menu c r D (Order69.Label a) (Fin l.length)) :
    (Test69.scalar l m (Fit70.order back O)).holds (ops R) (envM x) ↔
    ∀ w, ¬Fails (Pivot.weighted m.table)
      (Pivot.reader (direction l x h) (Fit70.order back O)) r w := by
  erw [Test69.scalar_iff l x h, Pivot.test_iff]
  exact and_iff_right (Fit70.checks back O (direction l x h) ⟨ord.irr,ord.total,ord.trans⟩ 3)

local notation "C" => Table65.pass s z ans p T
local notation "u" => Slots68.menu (C) (code z) rows os
local notation "M" => Pivot69.menu l (u) (C).tests z.back (decode z) rows (legal z)

include ord in
theorem good_iff (check : Table66.checked s z ans p T = true) (size : p.alphabet ≤ b.alphabet) :
    Local72.Good b x (Batch71.part O s z ans p T b l rows os) ↔
    (∀ w, ¬Fails (Pivot.weighted (M).table)
      (Pivot.reader (direction l x h) (Fit70.order z.back O)) (Pivot69.cap (C).tests) w) ∧
    Race71.Tested O l x (u) (C) ∧
    ∀ cs : List B, Rank54.word (C).tests (C).program
      (Truth70.slate O l x h (u) cs (C).tests).report := by
  unfold Batch71.part
  rw [Table66.pass_eq _ _ _ _ _ ((Table66.checked_iff ..).mp check).1]
  change ((∀ q ∈ Pass71.clauses O z b l rows os (M) (Fit70.order z.back O) (C),
    q.holds (ops R) (envM x)) ∧
    ∀ j ∈ [Truth70.job O s z ans p T b l (u)], Word73.Runs b x j) ↔ _
  simp only [Pass71.clauses,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  erw [pivot O ord b l x h, Race71.exact_iff O ord l x h _ _ (Race69.generated s z ans p T),
    Word73.exact_iff O s z ans p T b l _ x h ord check size, and_assoc]

end EH26.Frame.Pass73
