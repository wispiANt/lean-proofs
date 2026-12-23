module

public import Bajnok.Both

@[expose] public section

namespace Bajnok.Wang
variable {K : Type*} [Field K] {n : ℕ} [NeZero n] {U V : ℤ → K} {g D E P Q R S t q : K} {i : ℤ}
namespace Frame
variable (f : Frame n U V 0 g 0 D E P Q R S)
include f

lemma first_fifth (x : Head U V 0 g t i) (z : H U V (i-2) = 0)
    (y : H U V (i-3) = 0) (ng : g ≠ 0) (nd : D ≠ 0) : P = 0 := by
  have c := f.constants x z
  have par : Params 0 g 0 D E t := ⟨x.nz,c.1,c.2⟩
  have act : Active U V (i+1) := by
    unfold Active
    rw [x.ux,x.vy,zero_add]
    exact ⟨mul_ne_zero (mul_ne_zero ng x.nz) x.act.1,mul_ne_zero (mul_ne_zero ng x.nz) x.act.2⟩
  have step := f.step par nd act (by rw [add_sub_cancel_right,x.second])
  rw [show i+1+1=i+2 by omega,x.second,x.first] at step
  have h3 := f.law.three (i+1)
  rw [add_sub_cancel_right,show i+1+2=i+3 by omega,show i+1+1=i+2 by omega,x.ux,x.vy2,
    step] at h3
  have ht : U i = -t*U (i-2) := by
    apply mul_right_cancel₀ x.act.2
    have h := x.first
    rw [x.pivot,x.base] at h
    linear_combination -h
  rw [ht] at h3
  obtain ⟨a,l⟩ := f.five_start x z y
  have h := f.five i
  rw [x.u,step,x.second,x.first] at h
  rw [x.base] at h h3
  apply mul_right_cancel₀ (mul_ne_zero x.nz x.hp)
  rw [x.base,zero_mul]
  linear_combination -h3 - t*h - t^3*U (i-2)*V i*a - t^2*U (i-2)*V i*l -
    g*t^3*U (i-2)*V i*c.2

omit [NeZero n] in
lemma head_eq (p : P = 0) (l : Q = D*(0+g*t)) (ng : g ≠ 0)
    (par : Params 0 g 0 D E t) (x : Head U V 0 g q i)
    (prev : H U V (i-2) = 0 ∨ H U V (i-1) = t*H U V (i-2)) : q = t := by
  obtain ⟨a,c,_⟩ := f.start_coeff x
  have e := par.d
  have eq : D+E*q=g*(0+g*q)-1 := by
    apply mul_right_cancel₀ x.nz
    linear_combination a
  by_cases ne : E ≠ g^2
  · apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination eq-e
  have d : D = -1 := by rw [not_ne_iff.mp ne] at e; linear_combination e
  have h := f.five (i-1)
  rw [show i-1-2=i-3 by omega,show i-1+3=i+2 by omega,show i-1-1=i-2 by omega,
    show i-1+2=i+1 by omega,sub_add_cancel,x.vy,x.vy2,x.second,x.first,p,l,d] at h
  have h' := f.five (i-2)
  rw [show i-2+1=i-1 by omega,show i-2-1=i-3 by omega,sub_add_cancel,
    show i-2+3=i+1 by omega,x.vy,x.first,p,l,d] at h'
  have four := f.four (i-2)
  rw [show i-2+1=i-1 by omega,show i-2-1=i-3 by omega,sub_add_cancel,x.v,d,not_ne_iff.mp ne] at four
  have res : g*(t-q)*(H U V (i-1)-q*H U V (i-2)) = 0 := by
    linear_combination h - q*h' - g*q*x.base - (g*q)^2*c + g*q^2*four
  by_contra bad
  have w := sub_eq_zero.mp ((mul_eq_zero.mp res).resolve_left
    (mul_ne_zero ng (sub_ne_zero.mpr (Ne.symm bad))))
  rcases prev with z|z
  · exact x.hp (by rw [w,z,mul_zero])
  exact bad (mul_right_cancel₀ (mul_ne_zero_iff.mp (w.symm.trans_ne x.hp)).2 (w.symm.trans z))

lemma single (ng : g ≠ 0) (nd : D ≠ 0) : False := by
  obtain ⟨s,t,y,z,u⟩ := f.long ng
  obtain ⟨a,c⟩ := f.constants y z
  have par : Params 0 g 0 D E t := ⟨y.nz,a,c⟩
  have p := f.first_fifth y z u ng nd
  have l := (f.five_start y z u).2
  apply Uniform.impossible (n := n) (b := 0) (g := g) (k := t) (U := U) (V := V)
  refine ⟨f.data,f.law,?_,y.nz,ng⟩
  unfold Ratio
  apply induction_two f.data
  intro i act prev prior
  have reg := regular f.data f.law i act.1 act.2
  suffices e : H U V i = t*H U V (i-1) from ⟨reg,e,f.step par nd act e⟩
  by_cases m : Active U V (i-1)
  · simpa using (prev m).2.2
  obtain ⟨q,x⟩ := f.head ng act m
  have eq : q = t := by
    apply f.head_eq p l ng par x
    by_cases w : Active U V (i-2)
    · right; simpa only [show i-2+1=i-1 by omega] using (prior w).2.2
    left
    rw [h_def,show i-2+1=i-1 by omega,x.v,mul_zero,(no_active f.law w).2.1,sub_zero]
  rw [x.first,eq]

end Frame
end Bajnok.Wang
#print axioms Bajnok.Wang.Frame.single
