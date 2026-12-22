module

public import EH26.LawsTargets

@[expose] public section
namespace EH26.Laws.Clock
open Erdos838.Core EH25.Geo Registers
variable {k d Z : Nat} (S : Band.Source k d) (hk : 8 ≤ k) (hz : 0 < Z)

abbrev I := S.F.windows (Observe.hd S) Z hz
def target (t : Nat) := d*((I S hz).mass - (I S hz).used t)
def threshold (t : Nat) :=
  if t = 0 then (S.F.pts.length:Rat)⁻¹ else dy (target S hz t).floor.toNat

theorem start : target S hz 0 = S.F.pts.length.log2 := by
  have u := (I S hz).upper
  have a : (I S hz).used 0 = 0 := by
    unfold Extract.Intervals.used
    rw [Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]
    change (if 0 ≤ _ then _ else 0) = 0
    split <;> grind
  rw [target,a,show (I S hz).mass-0 = (I S hz).mass by grind,Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Observe.hd S)))

include hk in
theorem decreases {i j : Nat} (h : i ≤ j) : target S hz j ≤ target S hz i := by
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (Rat.le_of_lt ((I S hz).width_pos hk))
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  unfold Extract.Intervals.used
  change _ - (if 0 ≤ _ then _ else 0) ≤ _ - (if 0 ≤ _ then _ else 0)
  split <;> split <;> grind

include hk in
theorem nonneg {i : Nat} (hi : i ≤ (k-1)*Z) : 0 ≤ target S hz i := by
  have h : (i:Rat)*(I S hz).width ≤ 1 := by
    have u : i ≤ k*Z := Nat.le_trans hi (Nat.mul_le_mul_right Z (Nat.sub_le ..))
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hz)
    rw [Rat.mul_assoc,Extract.Intervals.width,show (I S hz).Z = Z by rfl,Rat.div_mul_cancel
      (Rat.ne_of_gt (Rat.natCast_pos.mpr hz)),Rat.one_mul]
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (show 0 < k by omega))
    rw [Rat.mul_assoc,Extract.unit,Rat.div_mul_cancel (Rat.ne_of_gt
      (Rat.natCast_pos.mpr (show 0 < k by omega))),Rat.mul_one,Rat.mul_comm (Z:Rat)]
    rw [← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr u
  have p : 0 ≤ (I S hz).mass := div_nn Rat.natCast_nonneg (Rat.natCast_pos.mpr (Observe.hd S))
  apply Rat.mul_nonneg Rat.natCast_nonneg
  unfold Extract.Intervals.used
  change 0 ≤ _ - (if 0 ≤ _ then _ else 0)
  split <;> grind

include hk in
theorem mono {i j : Nat} (h : i ≤ j) (hj : j ≤ (k-1)*Z) :
    (target S hz j).floor.toNat ≤ (target S hz i).floor.toNat := by
  have p := one_floor _ 1 (nonneg S hk hz hj)
  have r := one_floor _ 1 (nonneg S hk hz (Nat.le_trans h hj))
  simp only [Rat.natCast_ofNat,Rat.mul_one] at p r
  have t := decreases S hk hz h
  apply Nat.le_of_not_lt
  intro u
  have v := Rat.natCast_le_natCast.mpr u
  rw [Nat.succ_eq_add_one,Rat.natCast_add,Rat.natCast_ofNat] at v
  grind

def targets (hk : 8 ≤ k) :
    Observe.Clock.Targets S.F ((k-1)*Z) (threshold S hz) where
  target := target S hz
  close i hi := by
    rw [threshold]
    split
    · rename_i h
      subst i
      rw [start]
      exact (initial (Observe.positive _)).1
    · exact rounded (nonneg S hk hz hi)
  first := rfl
  inc i hi := by
    have u := dy_le (mono S hk hz (Nat.le_succ i) hi)
    rw [threshold,threshold,if_neg (Nat.succ_ne_zero _)]
    split
    · rename_i e
      subst i
      rw [start] at u
      have a := one_floor (S.F.pts.length.log2:Rat) 1 Rat.natCast_nonneg
      simp only [Rat.natCast_ofNat,Rat.mul_one] at a
      exact Rat.le_trans (initial (Observe.positive _)).2
        (Rat.le_trans (dy_le (Rat.natCast_le_natCast.mp a.1)) u)
    · exact u
  unit i _ := by
    rw [threshold]
    split
    · exact Rat.le_trans (initial (Observe.positive _)).2 (dy_unit _)
    · exact dy_unit _

end EH26.Laws.Clock
