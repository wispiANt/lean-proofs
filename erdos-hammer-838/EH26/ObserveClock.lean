module

public import EH26.BandMarker
public import EH26.ObserveForce

/-! Fixed padded clock. Each slot has T+1 pairs of tests, followed
by a planar marker. The last pair forces the label on a negative answer. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open EH26.Geo.Words.Game.Marker

def block (d : Nat) := 2*(Param.cutoff d+1)+1
def beginAt (d s : Nat) := s*block d

def marker (S : Source k d) (P : Posterior S.F) :=
  let l := P.xs.filter fun x => decide (P.μ x ≤ maxAtom d)
  Classical.choice (S.observation (xs:=l) (List.Sublist.trans List.filter_sublist P.sub) P.μ
    (by
      intro x hx
      obtain ⟨m,b⟩ := List.mem_filter.mp hx
      exact ⟨Rat.le_of_lt (P.pos _ m),of_decide_eq_true b⟩)
    (by
      obtain ⟨u,t,w⟩ := Cutting.complement (show l.Sublist P.xs from List.filter_sublist)
      have a := P.normal
      rw [Cutting.total_perm P.μ w,total_append] at a
      have := total_nonneg u P.μ (fun _ hx => Rat.le_of_lt (P.pos _ (t.subset hx)))
      grind))

def question (P : Posterior F) (v : Rat) := fun x => decide (v ≤ P.μ x)

def negative (P : Posterior F) (v : Rat) (j : Nat) : Bool :=
  decide (∃ x ∈ ((Stage.plain P (question P v)).after j).xs, P.μ x < v)

abbrev Clock := Nat × Bool

def start (F : Frame k d) : State F Clock := (uniform F,(0,false))

namespace Clock
variable (S : Source k d) (v : Nat → Rat)

variable {m : Nat} {z : Trace}

theorem index (s j : Nat) (b : j < block d) :
    (beginAt d s + j) % block d = j ∧ (beginAt d s + j) / block d = s := by
  unfold beginAt
  rw [Nat.mul_comm,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b,
    Nat.add_mul_div_left _ _ (by omega : 0 < block d),Nat.div_eq_of_lt b,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem advance {s} (b : s < m) : beginAt d s + block d ≤ beginAt d m := by
  unfold beginAt
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ b

end Clock
end EH26.Observe
