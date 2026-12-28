module

public import Chord.PackedRectangleEnclosures

@[expose] public section

/-! Real evaluation of rational Taylor series in a packed coordinate. -/

namespace Chord.Packing.PackedRationalRectangle

def rationalHorner (cs : List ℚ) (x : PackedRationalRectangle) : PackedRationalRectangle :=
  cs.foldr (fun c p => (scalar c).add (x.mul p)) (scalar 0)

def realHorner (cs : List ℚ) (x : ℝ) : ℝ :=
  cs.foldr (fun c p => (c : ℝ)+x*p) 0

theorem rationalHorner_denominator (cs : List ℚ) (x : PackedRationalRectangle)
    (hx : 0 < x.denominator) : 0 < (rationalHorner cs x).denominator := by
  induction cs with
  | nil => exact (0 : ℚ).den_pos
  | cons c cs ih => exact denominator_add_pos c.den_pos (Nat.mul_pos hx ih)

theorem rationalHorner_value (cs : List ℚ) (x : PackedRationalRectangle)
    (hd : 0 < x.denominator) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (rationalHorner cs x).value X Y = realHorner cs (x.value X Y) := by
  induction cs with
  | nil =>
    change (scalar 0).value X Y = 0
    simpa only [Rat.cast_zero] using value_scalar 0 X Y
  | cons c cs ih =>
    change ((scalar c).add (x.mul (rationalHorner cs x))).value X Y =
      c+x.value X Y*realHorner cs (x.value X Y)
    rw [value_add _ _ hx hy c.den_pos (Nat.mul_pos hd (rationalHorner_denominator cs x hd)),
      value_scalar,value_mul,ih]

theorem realHorner_ofFn (n : ℕ) (c : ℕ → ℚ) (x : ℝ) :
    realHorner (List.ofFn (fun j : Fin n => c j)) x = ∑ j ∈ Finset.range n, (c j : ℝ)*x^j := by
  induction n generalizing c with
  | zero => simp [realHorner]
  | succ n ih =>
    rw [List.ofFn_succ,Finset.sum_range_succ']
    simp only [realHorner,List.foldr_cons,Fin.val_zero,Fin.val_succ,pow_zero,mul_one]
    change (c 0 : ℝ)+x*realHorner (List.ofFn (fun j : Fin n => c (j+1))) x =
      (∑ j ∈ Finset.range n, (c (j+1) : ℝ)*x^(j+1))+(c 0 : ℝ)
    rw [ih (fun j => c (j+1))]
    simp_rw [pow_succ,← mul_assoc]
    rw [← Finset.sum_mul]
    ring

end Chord.Packing.PackedRationalRectangle
