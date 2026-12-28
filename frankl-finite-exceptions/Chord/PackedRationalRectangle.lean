module

import all Mathlib.Basic.Real.Basic
public import Chord.PackedPolynomialExpr
public import Chord.RationalError
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Rational polynomials stored with a common positive denominator
and homogeneous degrees in the two rectangle coordinates. -/

namespace Chord.Packing
open PackedPolynomialExpr

structure PackedRationalRectangle where
  polynomial : PackedPolynomialExpr
  denominator : ℕ
  xDegree : ℕ
  yDegree : ℕ

namespace PackedRationalRectangle

def polynomialPower (p : PackedPolynomialExpr) : ℕ → PackedPolynomialExpr
  | 0 => .scalar 1
  | n+1 => .mul (polynomialPower p n) p

theorem evaluate_power (f : ℤ →+* ℝ) (xy : Fin 2 → ℝ) (p : PackedPolynomialExpr) (n : ℕ) :
    PackedPolynomialExpr.evaluate f xy (polynomialPower p n) =
      (PackedPolynomialExpr.evaluate f xy p)^n := by
  induction n with
  | zero => simp [polynomialPower,PackedPolynomialExpr.evaluate]
  | succ n ih => simp [polynomialPower,PackedPolynomialExpr.evaluate,ih,pow_succ]

def shiftDegree (p : PackedRationalRectangle) (xDegree yDegree : ℕ) : PackedPolynomialExpr :=
  .mul (.mul p.polynomial (polynomialPower (.add (.scalar 1) (.coordinate 0)) xDegree))
    (polynomialPower (.add (.scalar 1) (.coordinate 1)) yDegree)

noncomputable def value (p : PackedRationalRectangle) (X Y : ℝ) : ℝ :=
  evaluate (Int.castRingHom ℝ) ![X,Y] p.polynomial/
    ((p.denominator : ℝ)*(1+X)^p.xDegree*(1+Y)^p.yDegree)

def scalar (c : ℚ) : PackedRationalRectangle :=
  ⟨.scalar c.num,c.den,0,0⟩

def coordinate (lo hi : ℚ) (i : Fin 2) : PackedRationalRectangle :=
  let d := lo.den*hi.den
  ⟨.add (.scalar (lo.num*hi.den)) (.mul (.scalar (hi.num*lo.den)) (.coordinate i)),
    d, if i=0 then 1 else 0, if i=1 then 1 else 0⟩

def mul (p q : PackedRationalRectangle) : PackedRationalRectangle :=
  ⟨.mul p.polynomial q.polynomial,p.denominator*q.denominator,p.xDegree+q.xDegree,p.yDegree+q.yDegree⟩

def neg (p : PackedRationalRectangle) : PackedRationalRectangle :=
  { p with polynomial := .neg p.polynomial }

def add (p q : PackedRationalRectangle) : PackedRationalRectangle :=
  let dx := max p.xDegree q.xDegree
  let dy := max p.yDegree q.yDegree
  let den := Nat.lcm p.denominator q.denominator
  ⟨.add
      (.mul (.scalar (den/p.denominator : ℕ)) (p.shiftDegree (dx-p.xDegree) (dy-p.yDegree)))
      (.mul (.scalar (den/q.denominator : ℕ)) (q.shiftDegree (dx-q.xDegree) (dy-q.yDegree))),
    den,dx,dy⟩

theorem denominator_add_pos {p q : PackedRationalRectangle}
    (hp : 0 < p.denominator) (hq : 0 < q.denominator) :
    0 < (p.add q).denominator := Nat.lcm_pos hp hq

theorem value_scalar (c : ℚ) (X Y : ℝ) : (scalar c).value X Y = (c : ℝ) := by
  simp [value,scalar,PackedPolynomialExpr.evaluate,Rat.cast_def]

theorem value_coordinate (lo hi : ℚ) (i : Fin 2) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (coordinate lo hi i).value X Y =
      if i=0 then ((lo : ℝ)+(hi : ℝ)*X)/(1+X) else ((lo : ℝ)+(hi : ℝ)*Y)/(1+Y) := by
  have hlo : (lo.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr lo.den_ne_zero
  have hhi : (hi.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi.den_ne_zero
  have hX : (1+X : ℝ) ≠ 0 := by positivity
  have hY : (1+Y : ℝ) ≠ 0 := by positivity
  fin_cases i <;>
    simp [value,coordinate,PackedPolynomialExpr.evaluate,Rat.cast_def,Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    push_cast <;> field_simp [hlo,hhi,hX,hY] <;> ring

theorem value_mul (p q : PackedRationalRectangle) (X Y : ℝ) :
    (p.mul q).value X Y = p.value X Y*q.value X Y := by
  unfold mul value
  simp only [PackedPolynomialExpr.evaluate,Nat.cast_mul,pow_add]
  rw [div_mul_div_comm]
  congr 1
  ring

theorem value_neg (p : PackedRationalRectangle) (X Y : ℝ) :
    p.neg.value X Y = -(p.value X Y) := by simp [neg,value,PackedPolynomialExpr.evaluate,neg_div]

theorem value_add (p q : PackedRationalRectangle) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hp : 0 < p.denominator) (hq : 0 < q.denominator) :
    (p.add q).value X Y = p.value X Y+q.value X Y := by
  let dx := max p.xDegree q.xDegree
  let dy := max p.yDegree q.yDegree
  let A := 1+X
  let B := 1+Y
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hp' : 0 < (p.denominator : ℝ) := Nat.cast_pos.mpr hp
  have hq' : 0 < (q.denominator : ℝ) := Nat.cast_pos.mpr hq
  let den := Nat.lcm p.denominator q.denominator
  have hD : 0 < (den : ℝ) := Nat.cast_pos.mpr (Nat.lcm_pos hp hq)
  have hpMul : ((den/p.denominator : ℕ) : ℝ)*(p.denominator : ℝ) = (den : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left p.denominator q.denominator)
  have hqMul : ((den/q.denominator : ℕ) : ℝ)*(q.denominator : ℝ) = (den : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right p.denominator q.denominator)
  unfold add value shiftDegree
  simp only [PackedPolynomialExpr.evaluate, evaluate_power,Matrix.cons_val_zero,Matrix.cons_val_one,
    Int.coe_castRingHom,Int.cast_natCast]
  let P := evaluate (Int.castRingHom ℝ) ![X,Y] p.polynomial
  let Q := evaluate (Int.castRingHom ℝ) ![X,Y] q.polynomial
  change (((den/p.denominator : ℕ) : ℝ)*(P*A^(dx-p.xDegree)*B^(dy-p.yDegree))+
      ((den/q.denominator : ℕ) : ℝ)*(Q*A^(dx-q.xDegree)*B^(dy-q.yDegree)))/
      ((den : ℝ)*A^dx*B^dy) =
    P/((p.denominator : ℝ)*A^p.xDegree*B^p.yDegree)+
    Q/((q.denominator : ℝ)*A^q.xDegree*B^q.yDegree)
  rw [show ((den/p.denominator : ℕ) : ℝ) = (den : ℝ)/p.denominator from
    (eq_div_iff hp'.ne').mpr hpMul,
    show ((den/q.denominator : ℕ) : ℝ) = (den : ℝ)/q.denominator from
    (eq_div_iff hq'.ne').mpr hqMul]
  have hAxP : A^dx = A^p.xDegree*A^(dx-p.xDegree) := by
    rw [← pow_add,Nat.add_sub_of_le (le_max_left _ _)]
  have hAyP : B^dy = B^p.yDegree*B^(dy-p.yDegree) := by
    rw [← pow_add,Nat.add_sub_of_le (le_max_left _ _)]
  have hAxQ : A^dx = A^q.xDegree*A^(dx-q.xDegree) := by
    rw [← pow_add,Nat.add_sub_of_le (le_max_right _ _)]
  have hAyQ : B^dy = B^q.yDegree*B^(dy-q.yDegree) := by
    rw [← pow_add,Nat.add_sub_of_le (le_max_right _ _)]
  rw [add_div]
  congr 1
  · rw [hAxP,hAyP]
    field_simp [hA.ne',hB.ne',hp'.ne',hq'.ne',hD.ne'] <;> ring
  · rw [hAxQ,hAyQ]
    field_simp [hA.ne',hB.ne',hp'.ne',hq'.ne',hD.ne'] <;> ring

theorem value_nonneg_of_certificate (p : PackedRationalRectangle) (b : ℕ)
    (hB : p.polynomial.bound < 2^b)
    (hSign : 0 ≤ evaluate (RingHom.id ℤ)
      ![(2 : ℤ)^(b+1),(2 : ℤ)^((b+1)*(p.polynomial.degree 0+1))] p.polynomial)
    (hBits : (evaluate (RingHom.id ℤ)
      ![(2 : ℤ)^(b+1),(2 : ℤ)^((b+1)*(p.polynomial.degree 0+1))] p.polynomial).toNat &&&
      fastDigitMask b ((p.polynomial.degree 0+1)*(p.polynomial.degree 1+1)) = 0)
    {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ p.value X Y := by
  unfold value
  exact div_nonneg (evaluate_nonneg_of_packed_test p.polynomial b hB hSign hBits hx hy)
    (by positivity)

end PackedRationalRectangle

end Chord.Packing
