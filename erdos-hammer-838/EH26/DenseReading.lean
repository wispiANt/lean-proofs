module

public import EH26.DenseHead
public import EH26.LawsRealize
public import EH26.ObserveSchedule

/-! Actual marker observations in the padded posterior clock. The last
question of each slot fixes the reading on the entire updated support. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers
open Observe Observe.Clock Geo.Words.Game.Marker
open scoped Classical

variable {k d : Nat} {F : Band.Frame k d} {X : Type}

theorem common_after {P : Band.Posterior F} {f : Point → X} {j : Nat}
    (h : Occurs (Stage.plain P f).law j)
    {x y : Point} (hx : x ∈ ((Stage.plain P f).after j).xs)
    (hy : y ∈ ((Stage.plain P f).after j).xs) : f x = f y := by
  let T := Stage.plain P f
  obtain ⟨a,ha,rfl⟩ := (in_image ..).mp h
  rw [T.next ha] at hx hy
  exact ((T.C.mem ha).mp hx).2.trans ((T.C.mem ha).mp hy).2.symm

theorem later {A : Machine F X} {s : State F X} {z : Observe.Trace} {n : Nat}
    (hz : Occurs (A.run s n) z) {i j : Nat} (le : i ≤ j) (hj : j ≤ n) :
    (A.atTime s z j).1.xs ⊆ (A.atTime s z i).1.xs := by
  induction le with
  | refl => exact fun _ e => e
  | step h ih =>
    obtain ⟨_,ha,e,_⟩ := A.answered hz hj
    rw [e]
    exact fun _ hx => ih (by omega) (((A.turn _).range ha).1.subset hx)

variable (S : Band.Source k d) (v : Nat → Rat)

def instant (d a : Nat) := beginAt d a + 2*(Param.cutoff d+1)

theorem next (d a : Nat) : beginAt d (a+1) = instant d a+1 := by
  unfold instant beginAt block
  rw [Nat.succ_mul,Nat.add_assoc]

theorem earlier {a b : Nat} (h : a < b) : instant d a < beginAt d b := by
  change instant d a+1 ≤ beginAt d b
  rw [← next]
  exact Nat.mul_le_mul_right (block d) h

end EH26.Dense
