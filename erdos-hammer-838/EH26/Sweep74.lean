module

public import EH26.Local72
public import EH26.Race71Exact
public import EH26.Word73

/-! The private sweep part of a packet is accepted exactly when its races
and its word condition hold at every list of records. Pass73.good_iff is
the corresponding statement for a branching answer. -/

@[expose] public section
namespace EH26.Frame.Sweep74
open Std Trajectory Cert50 Cert64 Search57 Describe60
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni R.Enum
open Valued.Indexed Valued.Indexed.Flat
set_option maxHeartbeats 3000000
variable {A B : Type} [DecidableEq B] {a : Nat}
  (O : EH26.Sweep.Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid O)

section job
variable (l : Round A B) (b : Base) (block : Block b.rows b.cols)
  (u : Truth67.Menu B a) (p : Det53.Plan B)
  (x : b.pattern.Data) (h : Independent x block)

include ord in
/-- Both directions, including records coded only by padding letters. -/
theorem job_iff (size : l.new.length ≤ b.alphabet) :
    Word73.Runs b x (Fixed72.job O l b block u p) ↔
    ∀ cs : List B, Word53.word p.source
      (Truth70.slate O block x h u cs (Word53.lower p.source)).report := by
  unfold Fixed72.job
  dsimp only
  rw [Word73.recode l b x _ _ size]
  apply forall_congr'
  intro cs
  let T := Word53.lower p.source
  let w := Truth70.slate O block x h u cs T
  let packets := Truth66.packets block T (Truth70.charts O block u)
  let prog := (Payload67.raw p).compile ()
  have covered : Truth64.Covered block x h w T packets (Join65.alphabet l) prog := by
    apply Truth66.localized block x h T (Truth70.charts O block u) w (Truth70.mark O block x h u cs)
      (Truth70.marks O block x h u cs T) (Truth70.zero O block x h u cs)
    generalize prog = q
    induction q with
    | literal | guard => trivial
    | both _ _ ih jh => exact ⟨ih,jh⟩
    | neg _ ih | block _ _ ih => exact ih
    | atom => exact fun z _ f inc col => Truth70.realizes O block x h u cs T ord z f inc col
  have r := Truth64.word_iff block x h w T packets (Join65.alphabet l) prog covered _
    (Payload67.raw_eq p)
  rw [Truth70.colors O block x h u cs T] at r
  exact r.trans (Fixed70.word p.source w.report)
end job

variable (s : Schedule A) (z : Round A B) (ans : Cert64.Answer) (p : Cert64.Step) (T : Tests)
  (b : Base) (l : Block b.rows b.cols) (u : Truth67.Menu B a)
  (x : b.pattern.Data) (h : Independent x l)
local notation "D" => Table66.raw s z ans p T

theorem supported : Race69.Supported (D) := by
  intro cs miss
  change cs.length ∉ T.map Prod.fst at miss
  change (Lead52.termsAt T cs.length).map _ = []
  rw [Marks68.absent T _ miss,List.map_nil]

include ord in
theorem good_iff (size : z.new.length ≤ b.alphabet) :
    Local72.Good b x (Fixed72.part O s z ans p T b l u) ↔
    Race71.Tested O l x u (D) ∧
    ∀ cs : List B, Word53.word (Fixed67.plan (D)).source
      (Truth70.slate O l x h u cs (Word53.lower (Fixed67.plan (D)).source)).report := by
  unfold Fixed72.part
  change ((∀ q ∈ [Race71.scalar O l u (D)], q.holds (ops R) (envM x)) ∧
    ∀ j ∈ [Fixed72.job O z b l u (Fixed67.plan (D))], Word73.Runs b x j) ↔ _
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  erw [Race71.exact_iff O ord l x h u _ (supported s z ans p T),job_iff O ord z b l u _ x h size]

end EH26.Frame.Sweep74
