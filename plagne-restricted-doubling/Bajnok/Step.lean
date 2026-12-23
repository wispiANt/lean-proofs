module

public import Bajnok.Delta

@[expose] public section

namespace Bajnok.Wang
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g A D E P Q R S t : K} {i : ℤ}

structure Params (b g A D E t : K) : Prop where
  nz : t ≠ 0
  a : A = b*(b+g*t)
  d : D+E*t = g*(b+g*t)-1

lemma change_eq {p q h z : K} (par : Params b g A D E t) (e : h = t*p)
    (r : h = (b*g-1)*q)
    (a : (p+g^2*q)*(z+b^2*q)-b*g*q^2 = (A*p+D*h+E*z)*q) :
    D*q*(z-t*h) = 0 := by
  have eq := par.d
  rw [par.a] at a
  linear_combination t*a + (z+b^2*q-b*(b+g*t)*q)*(e-r) +
    q*z*eq

namespace Frame
variable (f : Frame n U V b g A D E P Q R S)
include f

lemma switches (act : Active U V i) (h : H U V i = t*H U V (i-1))
    (bad : H U V (i+1) ≠ t*H U V i) (hi : H U V i ≠ 0) :
    U (i-1) = g * U i ∧ U (i+1) = b * U i ∧
    V (i-1) = g * V i ∧ V (i+1) = b * V i := by
  have calcX (X : ℤ → K)
      (l : (X (i+1)-b*X i)*H U V (i-1) = (g*X i-X (i-1))*H U V i)
      (r : (X (i+1)-b*X i)*H U V i = (g*X i-X (i-1))*H U V (i+1)) :
      X (i-1) = g * X i ∧ X (i+1) = b * X i := by
    have e : X (i-1) = g * X i := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr bad)
      linear_combination r - t*l - (X (i+1)-b*X i)*h
    rw [e,sub_self,zero_mul] at r
    exact ⟨e,sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_right hi)⟩
  exact ⟨(calcX U (f.law.leftU i act.2) (f.law.rightU i)).1,
    (calcX U (f.law.leftU i act.2) (f.law.rightU i)).2,
    calcX V (f.law.leftV i) (f.law.rightV i act.1)⟩

lemma step [NeZero n] (par : Params b g A D E t) (nd : D ≠ 0)
    (act : Active U V i) (h : H U V i = t*H U V (i-1)) : H U V (i+1) = t*H U V i := by
  by_contra bad
  obtain ⟨a,c,l,r⟩ := f.switches act h bad (regular f.data f.law i act.1 act.2)
  have eq : H U V i = (b*g-1)*(U i*V i) := by rw [h_def,a,r]; ring
  apply mul_ne_zero (mul_ne_zero nd (mul_ne_zero act.1 act.2)) (sub_ne_zero.mpr bad)
  apply change_eq par h eq
  have x : H U V (i-1)+g^2*(U i*V i) = U (i-2)*V i := by
    rw [h_def,sub_add_cancel,show i-1-1=i-2 by omega,a,l]; ring
  have y : H U V (i+1)+b^2*(U i*V i) = U i*V (i+2) := by
    rw [h_def,add_sub_cancel_right,show i+1+1=i+2 by omega,c,r]; ring
  rw [x,y,← f.four,a,r]
  ring
end Frame
end Bajnok.Wang
