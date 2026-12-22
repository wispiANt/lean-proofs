module

public import EH26.SpeedSigns
public import Erdos838.Geometry

/-!
The four-set test follows from a horizontal realization of each code.
No assertion of planar realizability follows from passing the test.
-/

@[expose] public section
namespace EH26.Speed
open Erdos838.Geometry

def Drawn (r : Nat) (f : Signs) : Prop :=
  ∃ p : Nat → Point, (∀ i j, i < j → j ≤ r → (p i).x < (p j).x) ∧
    ∀ i j l, i < j → j < l → l ≤ r →
      if f i j l then slope (p i) (p j) < slope (p j) (p l)
      else slope (p j) (p l) < slope (p i) (p j)

private theorem between {p q t : Point} (pq : p.x < q.x) (qt : q.x < t.x) :
    (slope p q < slope q t → slope p q < slope p t ∧ slope p t < slope q t) ∧
    (slope q t < slope p q → slope q t < slope p t ∧ slope p t < slope p q) := by
  have calcSlope (a b : Point) (lt : a.x < b.x) :
      slope a b * (b.x - a.x) = b.y - a.y :=
    Rat.div_mul_cancel (show b.x - a.x ≠ 0 by grind)
  have x := calcSlope p q pq
  have y := calcSlope q t qt
  have z := calcSlope p t (by grind)
  have a : 0 < q.x - p.x := by grind
  have b : 0 < t.x - q.x := by grind
  have c : 0 < t.x - p.x := by grind
  constructor <;> intro h <;>
    have u := (Rat.mul_lt_mul_right a).mpr h <;>
    have v := (Rat.mul_lt_mul_right b).mpr h <;>
    constructor <;> rw [← Rat.mul_lt_mul_right c] <;> grind

theorem Drawn.packet {r : Nat} {f : Signs} (h : Drawn r f) : Packet r f := by
  obtain ⟨p,ord,ori⟩ := h
  intro w x y z wx xy yz zr
  have a := ori w x y wx xy (by omega)
  have b := ori w x z wx (by omega) zr
  have c := ori w y z (by omega) yz zr
  have d := ori x y z xy yz zr
  have t := between (ord w x wx (by omega)) (ord x y xy (by omega))
  have u := between (ord w x wx (by omega)) (ord x z (by omega) zr)
  have v := between (ord w y (by omega) (by omega)) (ord y z yz zr)
  grind

end EH26.Speed
