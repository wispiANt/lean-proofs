module

public import EH26.LawsWindows
public import EH26.SlackSchedule

/-! A marker tape for the doubled schedule spells the register
prefixes required by the ordinary reduction. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

namespace Slots
variable {K N C : Nat} (S : Band.Source k d) (g : Provider S.F C) (v : Nat → Rat)
    (l : Laws.Source.Tape Observe.Trace k d K N)

def index (i : Nat) := i/(len d*S.F.q)

theorem current {i t : Nat} (hi : i ∈ inst S.F t) : index S i = t := by
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
  have p : 0 < len d*S.F.q := Nat.mul_pos (by unfold len block; omega) S.F.many
  have e : 2*beginAt d t = t * len d := by
    rw [beginAt,len,← Nat.mul_assoc,Nat.mul_comm 2 t,Nat.mul_assoc]
  rw [index,Nat.one_mul,e,Nat.mul_assoc,Nat.mul_comm t,Nat.add_comm,
    Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt hj,Nat.zero_add]

theorem inside {i : Nat} (hi : i ∈ ((calendar S.F N).slots.map (calendar S.F N).inst).flatten) :
    index S i < N := by
  obtain ⟨ls,h,u⟩ := List.mem_flatten.mp hi
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  rw [current S u]
  exact List.mem_range.mp ht

def labels : tag S g v N where
  first x := l.letter x 0
  reg i := l.word (index S i+1)
  full := l.word N
  sees := by
    intro i hi x _ y _ e
    exact l.read (inside S hi) e 0 (Nat.succ_pos _)
  reads := by
    intro i hi x _ y _ e
    exact l.shrink (inside S hi) (Nat.le_refl _) e
  refines := by
    intro i _ j hj lt x _ y _ _ e
    exact l.shrink (Nat.succ_le_succ (Nat.div_le_div_right (Nat.le_of_lt lt))) (inside S hj) e

theorem spelling :
    (source S g v N (labels S g v l)).Spelling l := by
  refine ⟨fun _ _ => rfl,?_,fun _ _ => rfl⟩
  intro t _ i hi x _
  change l.word (index S i+1) x = _
  rw [current S hi]

end Slots
end EH26.Slack
