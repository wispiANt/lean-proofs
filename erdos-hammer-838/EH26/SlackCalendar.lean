module

public import EH26.SlackBatch

/-! Calendar with two instants per action and all q band rows. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

variable {C : Nat}

namespace Slots
variable {S : Source k d} {G : Provider S.F C} {v : Nat → Rat} {m : Nat} {z : Trace}
open Observe.Clock (index advance)

open Observe.Clock (span)
def len (d : Nat) := 2*block d

theorem len_eq (d : Nat) : len d = 4*(Param.cutoff d+1)+2 := by
  unfold len block; omega

theorem stop (d m : Nat) :
    2*beginAt d (m+1) = 2*beginAt d m + len d := by
  rw [beginAt,beginAt,Nat.succ_mul m,Nat.mul_add]; rfl

def inst (F : Frame k d) (s : Nat) := span F (2*beginAt d s) (len d)

theorem all_times (F : Frame k d) (m : Nat) :
    ((List.range m).map (inst F)).flatten = List.range (2*beginAt d m * F.q) := by
  induction m with
  | zero => simp [beginAt]
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.flatten_append,ih,stop,Nat.add_mul]
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,
      inst,span,List.range_eq_range']
    rw [← List.range'_append_1]
    simp

def calendar (F : Frame k d) (m : Nat) : Machine.Calendar F (2*beginAt d m) where
  slots := List.range m
  unique := List.nodup_range
  inst := inst F
  sorted := by rw [all_times]; exact List.pairwise_lt_range
  bound := by
    rw [all_times]
    intro i hi
    exact (Nat.div_lt_iff_lt_mul F.many).mpr (List.mem_range.mp hi)

def fees (S : Source k d) (G : Provider S.F C) (v : Nat → Rat) (z : Trace) (s : Nat) :=
  prod (List.range' (2*beginAt d s) (len d)) (tax S G v z)

theorem complete (hz : Occurs (law S G v m) z) :
    Ledger.U (M S G v) (initial S.F) z = Laws.paid (fees S G v z) m := by
  rw [Ledger.U,Ledger.formula,(Machine.valid _ hz).1]
  clear hz
  induction m with
  | zero => simp [beginAt,prod,Laws.paid]
  | succ m ih =>
    rw [Laws.paid,← ih]
    change prod (List.range (2*beginAt d (m+1))) (tax S G v z) =
      prod (List.range (2*beginAt d m)) (tax S G v z) * fees _ _ _ _ _
    rw [fees,← prod_append,List.range_eq_range',List.range_eq_range',stop]
    rw [← List.range'_append_1,Nat.zero_add]

end Slots
end EH26.Slack
