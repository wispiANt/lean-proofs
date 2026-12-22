module

public import EH26.EnumDirections

/-! Rational polynomial values at an algebraic number form a field.
Algebraicity of their values follows using isolating formulas. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

def In (x y : R) := ∃ p : Z, ∃ d : Int, d ≠ 0 ∧ val p x = y * cast d

namespace In
variable {x y z w : R}

theorem self (x : R) : In x x :=
  ⟨[0,1],1,by decide,by simp only [cons,nil,cast_zero,cast_one]; grind⟩

theorem ofRat (x : R) (q : Rat) : In x (rat q) :=
  ⟨[q.num],q.den,by have := q.den_pos; omega,by
    rw [cons,nil,show rat q * cast q.den = cast q.num from rat_num q]; grind⟩

theorem ofInt (x : R) (a : Int) : In x (cast a) := ofRat x a
theorem zero (x : R) : In x 0 := ofRat x 0

theorem add (u : In x y) (v : In x z) : In x (y+z) := by
  obtain ⟨p,a,hp,e⟩ := u
  obtain ⟨q,b,hq,f⟩ := v
  refine ⟨zadd (zscale b p) (zscale a q),a*b,Int.mul_ne_zero hp hq,?_⟩
  rw [add_val,scale_val,scale_val,e,f,cast_mul]
  grind

theorem mul (u : In x y) (v : In x z) : In x (y*z) := by
  obtain ⟨p,a,hp,e⟩ := u
  obtain ⟨q,b,hq,f⟩ := v
  refine ⟨zmul p q,a*b,Int.mul_ne_zero hp hq,?_⟩
  rw [mul_val,e,f,cast_mul]
  grind

theorem neg (u : In x y) : In x (-y) := by
  have v := (ofInt x (-1)).mul u
  rw [cast_neg,cast_one,show (-1:R)*y = -y by grind] at v
  exact v

theorem sub (u : In x y) (v : In x z) : In x (y-z) := by
  rw [show y-z = y + -z by grind]
  exact u.add v.neg

theorem poly (u : In x y) (p : Z) : In x (val p y) := by
  induction p with
  | nil => rw [nil]; exact zero _
  | cons a l ih => rw [cons]; exact (ofInt _ _).add (u.mul ih)

theorem ofMul (u : In x (y * cast a)) (h : a ≠ 0) : In x y := by
  obtain ⟨p,d,r,e⟩ := u
  exact ⟨p,a*d,Int.mul_ne_zero h r,by rw [e,cast_mul]; grind⟩

theorem trans (u : In x y) (v : In y z) : In x z := by
  obtain ⟨p,a,h,e⟩ := v
  exact ofMul (e ▸ (u.poly p)) h

theorem ofRead (x : R) (n : Nat) (v : Vec n) : In x (read x n v) :=
  ⟨_,(clear n v).2,by
    intro e
    have := clear_pos n v
    rw [e,cast_zero] at this; exact lt_irrefl 0 this,clear_eq ..⟩

theorem algebraic (hx : Algebraic x) (u : In x y) : Algebraic y := by
  obtain ⟨p,d,z,h⟩ := u
  obtain ⟨i,g⟩ := isolate hx
  let s : Sentence := .both (i.pin (.var 0 0 0))
    (.equal (polyTerm (.var 0 0 0) p) (.mul (.var 0 0 1) (.int d)))
  have a (M : Matrix R 1 2) :
      s.holds (ops R) (extend (ops R) M zeroEnv) ↔ M 0 0 = x ∧ val p (M 0 0) = M 0 1 * cast d := by
    simp [s,Sentence.holds,Isolator.pin_iff,eval_polyTerm,Term.eval,extend,g]
    intro; rfl
  have v : (Sentence.ex 1 2 s).holds (ops R) zeroEnv :=
    ⟨fun _ j => if j = 0 then x else y,(a _).mpr ⟨rfl,h⟩⟩
  obtain ⟨M,t,k⟩ := (algebraic_matrix s).mp v
  obtain ⟨e,f⟩ := (a M).mp t
  rw [e,h] at f
  have yv : y = M 0 1 := by have := cast_nz z; grind
  rw [yv]; exact k _ _

theorem constant_nz {a : Int} {p : Z} (m : Minimal y (a::p)) (ny : y ≠ 0) : a ≠ 0 := by
  rintro rfl
  have e := m.1.2
  rw [cons,cast_zero,AddCommMonoid.zero_add] at e
  have nz : polynomial p ≠ 0 := by
    intro h
    apply m.1.1
    rw [zero_iff]
    exact List.forall_mem_cons.mpr ⟨rfl,(zero_iff _).mp h⟩
  have := m.2 p ⟨nz,(Lean.Grind.Field.of_mul_eq_zero e).resolve_left ny⟩
  simp at this; omega

theorem inv (hx : Algebraic x) (u : In x y) (ny : y ≠ 0) : In x y⁻¹ := by
  obtain ⟨q,m,_⟩ := minimum (algebraic hx u)
  cases q with
  | nil => exact (m.1.1 (P.ext nil)).elim
  | cons a p =>
    have h := m.1.2
    rw [cons] at h
    have eq : -(val p y) = y⁻¹ * cast a := by have := mul_inv ny; grind
    apply ofMul _ (constant_nz m ny)
    rw [← eq]
    exact (u.poly _).neg

theorem solve (hx : Algebraic x) (v : In x z) (nz : z ≠ 0)
    (u : In x w) (e : w + z*y = 0) : In x y := by
  have g : y = -w * z⁻¹ := by have := mul_inv nz; grind
  rw [g]
  exact u.neg.mul (inv hx v nz)

end In

end EH26.Sweep.Scalar.Field.Uni.R.Enum
