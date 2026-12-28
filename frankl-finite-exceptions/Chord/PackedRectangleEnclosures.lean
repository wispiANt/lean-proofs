module

public import Chord.PackedRectangleSoundness

@[expose] public section

/-! Compact rectangle enclosures carry the packed polynomial and exact
rational magnitude and error metadata through arithmetic. -/

namespace Chord.Packing.PackedRationalRectangle

structure Enclosure where
  approx : PackedRationalRectangle
  magnitude : ℚ
  error : ℚ

namespace Enclosure

def ValidAt (e : Enclosure) (s X Y f : ℝ) : Prop :=
  0 < e.approx.denominator ∧ RationalError s f (e.approx.value X Y) e.magnitude e.error

def constant (q : ℚ) : Enclosure := ⟨scalar q,|q|,0⟩

def add (e g : Enclosure) : Enclosure :=
  ⟨e.approx.add g.approx,e.magnitude+g.magnitude,e.error+g.error⟩

def neg (e : Enclosure) : Enclosure :=
  ⟨e.approx.neg,e.magnitude,e.error⟩

def mul (e g : Enclosure) : Enclosure :=
  ⟨e.approx.mul g.approx,e.magnitude*g.magnitude,
    e.magnitude*g.error+g.magnitude*e.error+e.error*g.error⟩

def tighten (e : Enclosure) (M : ℚ) : Enclosure := { e with magnitude := M }

theorem constant_validAt (q : ℚ) (s X Y : ℝ) : (constant q).ValidAt s X Y q := by
  refine ⟨q.den_pos,?_⟩
  change RationalError s q ((scalar q).value X Y) |q| 0
  rw [value_scalar]
  exact RationalError.constant s q

theorem ValidAt.add {e g : Enclosure} {s X Y f h : ℝ}
    (he : e.ValidAt s X Y f) (hg : g.ValidAt s X Y h) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (e.add g).ValidAt s X Y (f+h) := by
  refine ⟨denominator_add_pos he.1 hg.1,?_⟩
  change RationalError s (f+h) ((e.approx.add g.approx).value X Y)
    (e.magnitude+g.magnitude) (e.error+g.error)
  rw [value_add _ _ hx hy he.1 hg.1]
  exact he.2.add hg.2

theorem ValidAt.neg {e : Enclosure} {s X Y f : ℝ} (he : e.ValidAt s X Y f) :
    e.neg.ValidAt s X Y (-f) := by
  refine ⟨he.1,?_⟩
  change RationalError s (-f) (e.approx.neg.value X Y) e.magnitude e.error
  rw [value_neg]
  exact he.2.neg

theorem ValidAt.mul {e g : Enclosure} {s X Y f h : ℝ}
    (he : e.ValidAt s X Y f) (hg : g.ValidAt s X Y h) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (e.mul g).ValidAt s X Y (f*h) := by
  refine ⟨Nat.mul_pos he.1 hg.1,?_⟩
  change RationalError s (f*h) ((e.approx.mul g.approx).value X Y)
    (e.magnitude*g.magnitude) (e.magnitude*g.error+g.magnitude*e.error+e.error*g.error)
  rw [value_mul]
  exact he.2.mul hg.2 hs hs'

theorem ValidAt.nonneg {e : Enclosure} {X Y f : ℝ} {b : ℕ}
    (he : e.ValidAt 1 X Y f) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : PackedSign (e.approx.subtract (scalar e.error)) b) : 0 ≤ f :=
  target_nonneg_of_error_and_packed_sign h he.1 hx hy he.2

end Enclosure
end Chord.Packing.PackedRationalRectangle
