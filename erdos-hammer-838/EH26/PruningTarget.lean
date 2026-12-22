module

public import EH26.PruningRate

/-! The lower endpoint of every paid slot dominates the price of its
stage, also when the log-size interval is clipped at the top. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Slots
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source EH25.Geo
open EH25.Opt (mBase)
open Extract (unit eta)
open Cells.Grid (logL)
variable {k d Z a : Nat}

theorem stage_target (S : Band.Source k d) (hk : 8 ≤ k) (hz : 0 < Z)
    (ha : a < (k-1)*Z) :
    Extract.price k ((Dense.schedule k Z hz).level a)*d ≤ Clock.target S hz (a+1) := by
  let j := (Dense.schedule k Z hz).level a
  let I := Clock.I S hz
  have hj : j < k := ((Dense.schedule k Z hz).range a ha).2
  have le : a+1 + j*Z ≤ k*Z := by
    have v : (j-1)*Z ≤ (k-1)*Z-1-a := by
      change ((((k-1)*Z-1-a)/Z+1)-1)*Z ≤ _
      rw [Nat.add_sub_cancel]; exact Nat.div_mul_le_self ..
    have p : 1 ≤ j := ((Dense.schedule k Z hz).range a ha).1
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_mul,Nat.one_mul] at v
    have := Nat.mul_le_mul_right Z p
    rw [Nat.one_mul] at this
    have g : (k-1)*Z = k*Z-Z := by rw [Nat.sub_mul,Nat.one_mul]
    omega
  have b : unit k*k = 1 := Rat.div_mul_cancel (Rat.ne_of_gt
    (Rat.natCast_pos.mpr (show 0 < k by omega)))
  have z : I.width * Z = unit k := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hz))
  have bound : ((a+1:Nat):Rat)*I.width + (j:Rat)*unit k ≤ 1 := by
    have e := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le)
      (Rat.le_of_lt (I.width_pos hk))
    rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,Rat.add_mul,
      Rat.mul_assoc,Rat.mul_assoc (k:Rat),Rat.mul_comm (Z:Rat),z,Rat.mul_comm (k:Rat),b] at e
    exact e
  have upper : (j:Rat)*unit k ≤ I.mass := by
    obtain ⟨pm,h⟩ := Extract.unit_base hk
    have r : 2/(mBase k:Rat) ≤ unit k := by
      apply Rat.le_of_mul_le_mul_right _ pm
      rw [Rat.div_mul_cancel (Rat.ne_of_gt pm)]; grind
    have f := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hj)
      (Rat.le_of_lt (Extract.unit_bounds hk).1)
    rw [Nat.succ_eq_add_one,Rat.natCast_add,Rat.natCast_ofNat] at f
    have := I.lower
    grind
  rw [Rat.mul_comm]
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  change (j:Rat)*unit k ≤ I.mass - (if 0 ≤ I.mass-1+((a+1:Nat):Rat)*I.width
    then I.mass-1+((a+1:Nat):Rat)*I.width else 0)
  split <;> grind

def cut (k d j : Nat) := ((Extract.price k j - eta k)*d).floor.toNat + 1

theorem cut_bounds (hk : 8 ≤ k) {j} (hj : 1 ≤ j) :
    (Extract.price k j - eta k)*d ≤ cut k d j ∧
      (cut k d j:Rat) ≤ (Extract.price k j - eta k)*d + 1 := by
  obtain ⟨p,b⟩ := Extract.unit_bounds hk
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hj) (Rat.le_of_lt p)
  rw [Rat.natCast_ofNat] at u
  have a := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt p)
  have c := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt p)
  have v : 0 ≤ Extract.price k j - eta k := by unfold Extract.price eta; grind
  have e := one_floor _ 1 (Rat.mul_nonneg v (Rat.natCast_nonneg (a:=d)))
  simp only [Rat.natCast_ofNat,Rat.mul_one] at e
  rw [cut,Rat.natCast_add,Rat.natCast_ofNat]
  constructor <;> grind

theorem margin (S : Band.Source k d) (hk : 8 ≤ k) (hz : 0 < Z)
    (ha : a < (k-1)*Z) {n : Nat} (ok : (n:Rat)+12*logL d+2 ≤ eta k*d) :
    cut k d ((Dense.schedule k Z hz).level a) + n + logL d*12 ≤
      (Clock.target S hz (a+1)).floor.toNat := by
  have h := stage_target S hk hz ha
  have c := (cut_bounds (d:=d) hk ((Dense.schedule k Z hz).range a ha).1).2
  have e := one_floor _ 1 (Clock.nonneg S hk hz ha)
  simp only [Rat.natCast_ofNat,Rat.mul_one] at e
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_add,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  grind

end EH26.Slack.Slots
