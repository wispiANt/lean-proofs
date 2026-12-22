module

public import EH26.UniReal

/-! Integer-polynomial roots and rational isolating intervals in the
scalar language. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open EH26.Geo.RealPlane
open scoped Classical

namespace R

def polynomial (l : List Int) : P R := P.H (l.map (ops R).int)
def Algebraic (x : R) : Prop := ∃ l, polynomial l ≠ 0 ∧ polynomial l x = 0

theorem rat_den (q : Rat) : 0 < (ops R).int q.den := by
  apply (lt_rat 0 (q.den:Rat)).mpr
  exact Rat.natCast_pos.mpr q.den_pos

theorem rat_num (q : Rat) : rat q * (ops R).int q.den = (ops R).int q.num := by
  change rat q * rat (q.den:Rat) = rat (q.num:Rat)
  have h := q.num_divInt_den
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at h
  have t := Rat.div_mul_cancel (a:=(q.num:Rat))
    (show (q.den:Rat) ≠ 0 by have := Rat.natCast_pos.mpr q.den_pos; grind)
  rw [h] at t
  rw [mul_rat]
  exact congrArg rat t

theorem rat_algebraic (q : Rat) : Algebraic (rat q) := by
  let l : List Int := [-q.num,q.den]
  have e (x : R) : polynomial l x = -(ops R).int q.num + x*(ops R).int q.den := by
    simp only [l,polynomial,List.map_cons,List.map_nil,P.val_H,ev_cons,ev_nil,ops]
    rw [Lean.Grind.Ring.intCast_neg]
    grind
  refine ⟨l,?_,by rw [e,rat_num]; grind⟩
  intro h
  have w := e (rat q + 1)
  rw [h,P.val_zero] at w
  have := rat_den q
  have := rat_num q
  grind

structure Isolator where
  coeff : List Int
  lower : Rat
  upper : Rat

def Isolator.accept (i : Isolator) (x : R) :=
  rat i.lower < x ∧ x < rat i.upper ∧ polynomial i.coeff x = 0

theorem isolate_root {x : R} {l : List Int} (h : polynomial l ≠ 0) (e : polynomial l x = 0) :
    ∃ q r : Rat, ∀ y, (Isolator.mk l q r).accept y ↔ y = x := by
  obtain ⟨a,u,f⟩ := P.gap true x (polynomial l).roots
  obtain ⟨b,v,g⟩ := P.gap false x (polynomial l).roots
  obtain ⟨q,aq,qx⟩ := dense (show a < x from u)
  obtain ⟨r,xr,rb⟩ := dense (show x < b from v)
  refine ⟨q,r,fun y => ?_⟩
  change rat q < y ∧ y < rat r ∧ polynomial l y = 0 ↔ y = x
  constructor
  · rintro ⟨s,t,w⟩
    have m := (P.mem _ _).mpr ⟨h,w⟩
    by_cases k : y < x
    · exact (f y m k (show a < y by grind)).elim
    by_cases j : x < y
    · exact (g y m j (show y < b by grind)).elim
    grind
  · rintro rfl; exact ⟨qx,xr,e⟩

theorem isolate {x : R} (hx : Algebraic x) :
    ∃ i : Isolator, ∀ y, i.accept y ↔ y = x := by
  obtain ⟨l,h,e⟩ := hx
  obtain ⟨q,r,k⟩ := isolate_root h e
  exact ⟨⟨l,q,r⟩,k⟩

def polyTerm (x : Term) : List Int → Term
  | [] => .int 0
  | a::l => .add (.int a) (.mul x (polyTerm x l))

theorem eval_polyTerm (e : Env R) (x : Term) (l : List Int) :
    (polyTerm x l).eval (ops R) e = polynomial l (x.eval (ops R) e) := by
  induction l with
  | nil =>
    simp only [polyTerm,Term.eval,polynomial,List.map_nil,P.val_H,ev_nil,ops]
    exact Lean.Grind.Ring.intCast_zero
  | cons a l ih => rw [polyTerm,Term.eval,Term.eval,Term.eval,ih]; rfl

def Isolator.pin (i : Isolator) (x : Term) : Sentence :=
  .both (.less (.int i.lower.num) (.mul x (.int i.lower.den)))
    (.both (.less (.mul x (.int i.upper.den)) (.int i.upper.num))
      (.equal (polyTerm x i.coeff) (.int 0)))

theorem mul_lt_den (q : Rat) (x y : R) :
    x * (ops R).int q.den < y * (ops R).int q.den ↔ x < y := by
  have t := rat_den q
  constructor
  · intro h
    by_cases k : y ≤ x
    · have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right k (show 0 ≤ (ops R).int q.den by grind)
      grind
    · grind
  · intro h; exact Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h t

theorem Isolator.pin_iff (i : Isolator) (e : Env R) (x : Term) :
    (i.pin x).holds (ops R) e ↔ i.accept (x.eval (ops R) e) := by
  simp only [pin,Sentence.holds,Term.eval,eval_polyTerm]
  change (ops R).int i.lower.num < _ * (ops R).int i.lower.den ∧
    _ * (ops R).int i.upper.den < (ops R).int i.upper.num ∧
    polynomial i.coeff (x.eval (ops R) e) = (ops R).int 0 ↔ _
  rw [← rat_num,← rat_num,mul_lt_den,mul_lt_den,
    show (ops R).int 0 = 0 from Lean.Grind.Ring.intCast_zero]
  rfl

end R
end EH26.Sweep.Scalar.Field.Uni
