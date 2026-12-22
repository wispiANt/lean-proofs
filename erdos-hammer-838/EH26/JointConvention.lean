module

public import EH26.JointCuts
public import EH26.JointPolygons

/-! All three conventions have the same strict asymptotic cuts,
independently of convergence. A single bit covers deleting all pairs
and singletons once n reaches 2^32. -/

@[expose] public section
namespace EH26.Joint
open EH26.Geo.RealPlane (rawF rawF_eq)
open EH26.Tail

theorem polygon_log {n : Nat} (hn : 2^32 ≤ n) :
    0 < polygonMin n ∧ (polygonMin n).log2 ≤ (rawF n).log2 ∧
      (rawF n).log2 ≤ (polygonMin n).log2+1 := by
  have hd : 32 ≤ n.log2 := Geo.log_large hn
  have h := Geo.f_log_lower (n:=n) (by omega)
  rw [← rawF_eq,Nat.pow_two] at h
  have q := Geo.f_lower n
  rw [← rawF_eq] at q
  have m := Nat.mul_le_mul_right n.log2 hd
  have b : (n.log2+1)+(n.log2+1) ≤ (rawF n).log2 := by omega
  have t : n+1 ≤ 2^(n.log2+1) := Nat.lt_log2_self
  have v := Nat.mul_le_mul (show n ≤ 2^(n.log2+1) by omega) t
  rw [← Nat.pow_add] at v
  have a := Nat.le_trans v ((Nat.le_log2 (show rawF n ≠ 0 by omega)).mp b)
  have r := (minimum n).2.2
  have e := discarded_eq n
  have y : rawF n ≤ polygonMin n * 2 := by omega
  refine ⟨by omega,Geo.log_mono (by omega),?_⟩
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt (show rawF n ≠ 0 by omega),Nat.pow_succ 2 ((polygonMin n).log2+1)]
  exact Nat.lt_of_le_of_lt y (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by decide))

theorem polygon_eq : Geo.cuts (normalized polygonMin) = Geo.tests := by
  rw [← nonempty_eq]
  apply Alt.close_tests
  intro ε p
  obtain ⟨N,h⟩ := large_log p
  refine ⟨2^32+N,?_⟩
  intro n hn
  obtain ⟨_,l,u⟩ := polygon_log (n:=n) (by omega)
  obtain ⟨s,t⟩ := h n (by omega)
  have pm : 0 < (n.log2:Rat) := by grind
  have ps := Rat.pow_pos (n:=2) pm
  have a := Rat.natCast_le_natCast.mpr l
  have b := Rat.natCast_le_natCast.mpr u
  rw [Rat.natCast_add,Rat.natCast_ofNat] at b
  have d := Rat.mul_le_mul_of_nonneg_left s (Rat.le_of_lt pm)
  have e := Rat.mul_le_mul_of_nonneg_left d (Rat.le_of_lt p)
  have v : 1 < ε*(n.log2:Rat)^2 := by grind
  unfold normalized
  constructor <;> apply Rat.le_of_mul_le_mul_right _ ps
  · rw [Rat.div_mul_cancel (Rat.ne_of_gt ps),Rat.div_mul_cancel (Rat.ne_of_gt ps)]
    exact a
  · rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt ps),Rat.div_mul_cancel (Rat.ne_of_gt ps)]
    grind

end EH26.Joint
