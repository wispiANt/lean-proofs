module

public import EH26.Chart70
public import EH26.Fixed70

/-! A fixed job specializes Payload67.fixed to an arbitrary finite
expression menu, retaining its actual plan compiler. -/

@[expose] public section
namespace EH26.Frame.Fixed72
open Std Trajectory Cert50 Search57 Cert64 Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Valued.Indexed Valued.Indexed.Flat
variable {A B : Type} [DecidableEq B] {a : Nat}
  (O : Sweep.Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid O)
  (l : Round A B) (b : Base) (block : Block b.rows b.cols)
  (u : Truth67.Menu B a) (p : Det53.Plan B)
  (x : b.pattern.Data) (ts : List Step) (endTests : Tests) (jobs : List (Truth65.Job b.alphabet))

def job : Truth65.Job b.alphabet :=
  let packets := Truth66.packets block (Word53.lower p.source) (Truth70.charts O block u)
  ⟨Guard B,Rank65.pull (Join65.decode l b) (oracle (Truth64.lookups block packets)),
    (Payload67.raw p).compile ()⟩

include ord in
theorem validate (size : l.new.length ≤ b.alphabet)
    (ok : (Truth65.assemble b ts endTests jobs).description.Accepts x)
    (included : job O l b block u p ∈ jobs)
    (mem : block ∈ b.lists) (cs : List B) :
    Word53.word p.source
      (Truth70.slate O block x (ok.1.2.1 block mem) u cs (Word53.lower p.source)).report := by
  let h := ok.1.2.1 block mem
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
  apply (Fixed70.word p.source w.report).mp
  apply (Truth64.word_iff block x h w T packets _ prog covered _ (Payload67.raw_eq p)).mp
  intro i
  let code : B → Fin b.alphabet := fun y =>
    ⟨l.new.idxOf y,Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (l.allB y)) size⟩
  have left (y : B) : Join65.decode l b (code y) = y := by
    simp only [Join65.decode,code,Word53.lookup (l.allB y),Option.getD_some]
  let c : Nat → Fin b.alphabet := fun j =>
    code (if hj : j < w.report.colors.length then w.report.colors.get ⟨j,hj⟩
          else w.report.colors.get i)
  have eq : Join65.decode l b ∘ (color c : Fin w.report.colors.length → Fin b.alphabet) =
      w.report.colors.get := by
    funext j
    simp [color,c,left,j.isLt]
  have r := (Truth65.assembled_iff b ts endTests jobs x).mp ok
  rw [← eq]
  exact (Rank65.run_map (Sweep.finite _) (Join65.alphabet l) (Join65.decode l b) _ _ _ _ _).mp
    (r.2 _ included _ (Nat.zero_lt_of_lt i.isLt) c i)

end EH26.Frame.Fixed72
