module

public import EH26.SlackThreshold

/-! The conditional force and the marker remain at the end
of each paired slot. -/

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


theorem marker_action (hz : Occurs (law S G v m) z) {s} (hs : s < m) :
    let i := beginAt d s + 2*(Param.cutoff d+1)
    (clock S G v).action (state S G v z i) = .side _ (marker S (state S G v z i).1).see := by
  intro i
  have b := advance (d:=d) hs
  have a : 2*(Param.cutoff d+1) < block d := by unfold block; omega
  have t : (state S G v z i).2.1 = i := (time hz (i:=i) (by unfold i; omega)).1
  have r : i % block d = 2*(Param.cutoff d+1) := (index s _ a).1
  simp only [clock,t,r,if_true]

theorem force_one (hz : Occurs (law S G v m) z) {s} (hs : s < m)
    (lo : post S G v z (2*(beginAt d s + 2*Param.cutoff d)) < v (s+1)) :
    post S G v z (2*(beginAt d s + 2*Param.cutoff d+1)+1) = 1 := by
  let i := beginAt d s + 2*Param.cutoff d+1
  have a := advance (d:=d) hs
  have b : i < beginAt d m := by unfold i; unfold block at a; omega
  have t : turn S G v z (2*i) = Stage.plain (path S G v z (2*i)).1 id := by
    rw [first hz (Nat.le_of_lt b)]
    unfold i
    rw [odd hz hs (Nat.le_refl _),if_pos lo,if_pos rfl]
    rfl
  obtain ⟨j,hj,r,_⟩ := (M S G v).answered hz (show 2*i < 2*beginAt d m by omega)
  apply singleton ((M S G v).label hz (2*i+1))
  change ((M S G v).atTime (initial S.F) z (2*i+1)).1.xs.length ≤ 1
  rw [r]
  change ((turn S G v z (2*i)).after j).xs.length ≤ 1
  change Occurs (turn S G v z (2*i)).law j at hj
  rw [t] at hj ⊢
  exact determined _ hj

theorem reached (hz : Occurs (law S G v m) z) {s} (hs : s < m) (u : v (s+1) ≤ 1) :
    v (s+1) ≤ post S G v z (2*beginAt d (s+1)) := by
  have a : beginAt d (s+1) = beginAt d s + block d := Nat.succ_mul _ _
  have b : 2*beginAt d (s+1) ≤ 2*beginAt d m := Nat.mul_le_mul_left 2 (by rw [a]; exact advance hs)
  by_cases h : post S G v z (2*(beginAt d s+2*Param.cutoff d)) < v (s+1)
  · have e := force_one hz hs h
    refine Rat.le_trans (show v (s+1) ≤ post S G v z (2*(beginAt d s+2*Param.cutoff d+1)+1)
      by rw [e]; exact u) (increases hz ?_ b)
    unfold block at a; omega
  apply Rat.le_trans (Rat.not_lt.mp h) (increases hz _ b)
  unfold block at a; omega

end Slots
end EH26.Slack
