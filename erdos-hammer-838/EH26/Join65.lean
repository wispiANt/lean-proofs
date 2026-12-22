module

public import EH26.Chain65End
public import EH26.Rank65
public import EH26.Truth65Jobs

/-! Read the same generated coefficient layout in the search and the ranked report. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Join65
open Std Trajectory Cert50 Search57 Cert64 Sweep.Flags Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Valued.Indexed.Flat
open scoped Classical
set_option maxHeartbeats 1600000
variable {A B J : Type} (s : Schedule A) (l : Round A B) (a : Answer) (p : Step) (T : Tests)
  (b : Base) (block : R.Enum.Block b.rows b.cols) (pack : Truth64.Packets block J B)
  (size : l.new.length ≤ b.alphabet)

def decode (i : Fin b.alphabet) := l.new[i.val]?.getD l.dummy

def alphabet : Sweep.Enum B := ⟨l.new,l.allB⟩

def ranked := Rank65.program (Table65.raw s l a p T) a.width

def job : Truth65.Job b.alphabet :=
  ⟨Guard B,Rank65.pull (decode l b) (oracle (Truth64.lookups block pack)),ranked s l a p T⟩

variable (x : b.pattern.Data) (ts : List Step) (endTests : Tests) (jobs : List (Truth65.Job b.alphabet))
local notation "C" => Table65.pass s l a p T

include size in
theorem validated
    (ok : (Truth65.assemble b ts endTests jobs).description.Accepts x)
    (included : job s l a p T b block pack ∈ jobs)
    (mem : block ∈ b.lists) (w : Slate B (Formal Nat R))
    (reads : Truth64.Covered block x (ok.1.2.1 block mem) w (C).tests pack (alphabet l)
      (ranked s l a p T)) :
    Round62.Generated (C) a.width ∧ Rank54.word (C).tests (C).program w.report := by
  refine ⟨Table65.generated s l a p T,?_⟩
  apply (Truth64.word_iff block x _ w (C).tests pack _ _ reads (C).program
    (Rank65.erase_eq (Table65.raw s l a p T) a.width)).mp
  intro i
  let code : B → Fin b.alphabet := fun y =>
    ⟨l.new.idxOf y,Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (l.allB y)) size⟩
  have left (y : B) : decode l b (code y) = y := by
    simp only [decode,code,Word53.lookup (l.allB y),Option.getD_some]
  let c : Nat → Fin b.alphabet := fun j =>
    code (if hj : j < w.report.colors.length then w.report.colors.get ⟨j,hj⟩
          else w.report.colors.get i)
  have eq : decode l b ∘ (color c : Fin w.report.colors.length → Fin b.alphabet) =
      w.report.colors.get := by
    funext j
    simp [color,c,left,j.isLt]
  have r := (Truth65.assembled_iff b ts endTests jobs x).mp ok
  rw [← eq]
  exact (Rank65.run_map (Sweep.finite _) (alphabet l) (decode l b) _ _ _ _ _).mp
    (r.2 _ included _ (Nat.zero_lt_of_lt i.isLt) c i)

end EH26.Frame.Join65
