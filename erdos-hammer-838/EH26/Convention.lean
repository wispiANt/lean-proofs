module

public import EH26.GeoShearMin
public import EH26.Transfer

/-! Adding the empty set changes each binary logarithm by at most one. -/

@[expose] public section
namespace EH26.Original
open EH26 Geo Tail Erdos838.Core

noncomputable def includingEmpty (n : Nat) := RealPlane.rawF n + 1

theorem plus_one (m : Nat) : (m+1).log2 ≤ m.log2+1 := by
  have t : m+1 ≤ 2^(m.log2+1) := Nat.lt_log2_self
  simpa only [Nat.log2_two_pow] using log_mono t

theorem negligible {ε : Rat} (p : 0 < ε) :
    Eventually (fun n => normalized f n ≤ normalized includingEmpty n ∧
      normalized includingEmpty n < normalized f n + ε) := by
  apply (large_log p).map
  intro n h
  rw [normalized,normalized,includingEmpty,RealPlane.rawF_eq]
  let M : Rat := n.log2
  have pm : 0 < M := by unfold M; grind
  have ps : 0 < M^2 := Rat.pow_pos pm
  have a := Rat.natCast_le_natCast.mpr (log_mono (Nat.le_succ (f n)))
  have b := Rat.natCast_le_natCast.mpr (plus_one (f n))
  rw [Rat.natCast_add] at b
  have d := Rat.mul_le_mul_of_nonneg_left h.1 (Rat.le_of_lt pm)
  have e := Rat.mul_le_mul_of_nonneg_left d (Rat.le_of_lt p)
  have u : 1 < ε*M^2 := by unfold M at *; grind
  constructor
  · apply Rat.le_of_mul_le_mul_right _ ps
    rw [Rat.div_mul_cancel (Rat.ne_of_gt ps),Rat.div_mul_cancel (Rat.ne_of_gt ps)]
    exact a
  · apply (Rat.div_lt_iff ps).mpr
    rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt ps)]
    unfold M at *
    grind

end EH26.Original
