module

public import EH26.GeoCap
public import EH26.JointLog

/-! Exact logarithmic growth is between the two integer-log bounds. -/

@[expose] public section
noncomputable section
namespace EH26.Joint
open EH26.Sweep.Scalar.Field.Uni EH26.Tail
open R (rat)
open Lean.Grind.OrderedRing

def ratio (f : Nat → Nat) (n : Nat) := binary (f n) / (binary n)^2

private theorem quotient {l h x y : R}
    (p : 0 < x) (a : l*x ≤ y) (b : y ≤ h*x) :
    l ≤ y/x ∧ y/x ≤ h := by
  have r := R.mul_inv (x:=x) (by grind)
  have eq : (y/x)*x = y := by
    change y*x⁻¹*x = y
    grind
  constructor
  · by_cases t : y/x < l
    · have := mul_lt_mul_of_pos_right t p
      grind
    · grind
  · by_cases t : h < y/x
    · have := mul_lt_mul_of_pos_right t p
      grind
    · grind

private theorem linear {l u p : Rat} {v : R} (a : 0 < l) (b : rat l ≤ v)
    (c : v ≤ rat u) (d : 0 ≤ p) :
    0 < v^2 ∧ rat (p/u^2)*v^2 ≤ rat p ∧ rat p ≤ rat (p/l^2)*v^2 := by
  have l0 : 0 < rat l := (R.lt_rat ..).mpr a
  have u0 : 0 < rat u := by grind
  have v0 : 0 < v := by grind
  have u1 : 0 < u := (R.lt_rat 0 _).mp u0
  have p1 : 0 ≤ rat (p/l^2) := (le_rat 0 _).mpr
    (Rat.mul_nonneg d (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos a))))
  have p2 : 0 ≤ rat (p/u^2) := (le_rat 0 _).mpr
    (Rat.mul_nonneg d (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos u1))))
  have vl := mul_le_mul_of_nonneg_left b (show 0 ≤ v by grind)
  have ll := mul_le_mul_of_nonneg_right b (show 0 ≤ rat l by grind)
  have vu := mul_le_mul_of_nonneg_left c (show 0 ≤ v by grind)
  have uu := mul_le_mul_of_nonneg_right c (show 0 ≤ rat u by grind)
  have up := mul_le_mul_of_nonneg_left
    (show v^2 ≤ rat u * rat u by grind) p2
  have lo := mul_le_mul_of_nonneg_left
    (show rat l * rat l ≤ v^2 by grind) p1
  have m (x : Rat) (px : 0 < x) : rat (p/x^2)*(rat x*rat x) = rat p := by
    rw [R.mul_rat x,R.mul_rat,show x*x = x^2 by grind,
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos px))]
  rw [m u u1] at up
  rw [m l a] at lo
  have := R.mul_pos v0 v0
  exact ⟨by grind,up,lo⟩

theorem sandwich (f : Nat → Nat) {n : Nat} (hn : 2 ≤ n) :
    rat (outer f n).1 ≤ ratio f n ∧ ratio f n ≤ rat (outer f n).2 := by
  let M : Rat := n.log2
  let H : Rat := (f n).log2
  obtain ⟨l,u⟩ := binary_bounds n
  obtain ⟨b,c⟩ := binary_bounds (f n)
  have p : 0 < M := Geo.log_pos hn
  have a : 0 ≤ H := Rat.natCast_nonneg
  have x := linear p l u a
  have y := linear p l u (show 0 ≤ H+1 by grind)
  have e : rat (H/(M+1)^2)*(binary n)^2 ≤ binary (f n) := by
    have k := x.2.1
    unfold H at k
    grind
  have r : binary (f n) ≤ rat ((H+1)/M^2)*(binary n)^2 := by
    have k := y.2.2
    unfold H at k
    grind
  exact quotient x.1 e r

end EH26.Joint
