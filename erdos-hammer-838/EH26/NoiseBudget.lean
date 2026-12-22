module

public import EH26.NoiseTotal
public import EH26.ParamSmall

/-! Explicit side allowance. The overhead coefficient is independent
of the provider, number of bands, slot thresholds and exponent. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Side
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open EH25.Opt (cap mBase)
open Cells.Grid (logL)
variable {k d : Nat}

theorem index_bound {n a : Nat} (b : a ≤ d^n) : a+1 ≤ 2^(n*logL d+1) := by
  have u : d ≤ 2^logL d := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by unfold logL; omega))
  have t := Nat.le_trans b (Nat.pow_le_pow_left u n)
  rw [← Nat.pow_mul,Nat.mul_comm (logL d)] at t
  have e : 0 < 2^(n*logL d) := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

theorem marker_size (S : Source k d) : codes k d ≤ 2^(52*logL d+1) := by
  have a : 16*mBase k ≤ d := by
    have b : 16*mBase k*mBase k ≤ d := Nat.le_trans (Nat.le_add_right ..) S.big
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by unfold mBase; omega)) b
  have b : Source.H k d + Source.H k d ≤ d^2 := by
    unfold Source.H
    have := Nat.mul_le_mul_right d a
    rw [Nat.pow_two]; grind
  have e := Nat.mul_le_mul_left (d^48) (Nat.mul_le_mul b b)
  rw [← Nat.pow_add,← Nat.pow_add] at e
  exact index_bound e

theorem overhead_bound {m C : Nat} (room : 31*m ≤ C) :
    (m:Rat)*overhead (2*logL d+1) (52*logL d+1) ≤ 2*((C:Rat)*logL d) := by
  have p : 1 ≤ logL d := by unfold logL; omega
  have t : m*(2*logL d+1+(52*logL d+1)+5) ≤ 2*(C*logL d) := by
    have a := Nat.mul_le_mul_left m (show 2*logL d+1+(52*logL d+1)+5 ≤ 62*logL d by omega)
    have b := Nat.mul_le_mul_right (logL d) room
    grind
  simpa only [overhead,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] using
    Rat.natCast_le_natCast.mpr t

end EH26.Noise.Side
