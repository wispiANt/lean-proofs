module

public import EH26.Name

/-!
Integer witnesses for the logarithmic interpretation. For M = log2 n and
H = log2 (f n) rounded down, actual logarithms are in [M,M+1) and [H,H+1).
We control even the two outer endpoints, uniformly on a tail.
-/

@[expose] public section
namespace EH26.Tail
open Erdos838.Core EH26.Geo

def normalized (f : Nat → Nat) (n : Nat) : Rat :=
  ((f n).log2 : Rat) / (n.log2 : Rat)^2

def outer (f : Nat → Nat) (n : Nat) : Box :=
  let M : Rat := n.log2
  let H : Rat := (f n).log2
  (H/(M+1)^2, (H+1)/M^2)

theorem log_interval {n : Nat} (h : 0 < n) :
    2^n.log2 ≤ n ∧ n < 2^(n.log2+1) := ⟨Nat.log2_self_le (by omega),Nat.lt_log2_self⟩

theorem round_loss {M H ε : Rat} (h : 1 ≤ M) (b : H/M^2 ≤ 2) (p : 0 < ε)
    (s : 6 < ε * M) :
    H/M^2 - ε < H/(M+1)^2 ∧ (H+1)/M^2 < H/M^2 + ε := by
  have m : 0 < M := by grind
  have m' : 0 < M+1 := by grind
  have iden : H/M^2 * M^2 = H := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos m))
  have lin := Rat.mul_le_mul_of_nonneg_right b (show 0 ≤ 2*M+1 by grind)
  have sq := Rat.mul_lt_mul_of_pos_right s m
  have wh := Rat.mul_lt_mul_of_pos_left (show M^2 < (M+1)^2 by grind) p
  constructor
  · exact (Rat.lt_div_iff (Rat.pow_pos m')).mpr (by grind)
  · exact (Rat.div_lt_iff (Rat.pow_pos m)).mpr (by grind)

theorem large_log {ε : Rat} (p : 0 < ε) :
    Eventually (fun n => 1 ≤ (n.log2 : Rat) ∧ 6 < ε * (n.log2 : Rat)) := by
  have k := (stages_ok _ p).1
  have u := Rat.lt_floor_add_one (8/ε)
  have t := Rat.intCast_le_intCast.mpr (show (8/ε).floor + 1 ≤ (stages ε : Int)
    by unfold stages; omega)
  rw [Rat.intCast_natCast] at t
  have v := (Rat.div_lt_iff p).mp (show 8/ε < (stages ε : Rat) by grind)
  refine ⟨2^stages ε,fun n hn => ?_⟩
  have l := (Nat.le_log2 (show n ≠ 0 by have : 0 < 2^stages ε := Nat.pow_pos (by decide); omega)).mpr hn
  have m := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr l) (Rat.le_of_lt p)
  have j := Rat.natCast_le_natCast.mpr (show 1 ≤ n.log2 by omega)
  exact ⟨by simpa using j,by grind⟩


variable {f : Nat → Nat} {b : Rat → Box}

theorem cap_tail {a : Nat → Rat} (cap : ∀ z, (cuts a).belowSup z → z ≤ 1) :
    Eventually (fun n => a n ≤ 2) := by
  apply Classical.byContradiction
  intro hn
  have h := cap (3/2) ⟨2,by decide +kernel,fun N => by
    apply Classical.byContradiction
    intro hh
    exact hn ⟨N,fun n hn' => by
      apply Classical.byContradiction
      intro h
      exact hh ⟨n,hn',by grind⟩⟩⟩
  exact absurd h (by decide +kernel)

theorem round_tail (cap : ∀ z, (cuts (normalized f)).belowSup z → z ≤ 1)
    {ε : Rat} (p : 0 < ε) :
    Eventually (fun n => normalized f n - ε < (outer f n).1 ∧
      (outer f n).2 < normalized f n + ε) :=
  ((cap_tail cap).both (large_log p)).map fun _ h => round_loss h.2.1 h.1 p h.2.2

end EH26.Tail
