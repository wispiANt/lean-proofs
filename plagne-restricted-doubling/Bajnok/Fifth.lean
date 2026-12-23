module

public import Bajnok.Head

@[expose] public section

namespace Bajnok.Wang
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g A D E P Q R S t : K} {i : ℤ}
namespace Frame
variable (f : Frame n U V b g A D E P Q R S)
include f

lemma five_start (x : Head U V b g t i) (z : H U V (i-2) = 0) (y : H U V (i-3) = 0) :
    R+S*t = E*(b+g*t)-g ∧ Q = D*(b+g*t) := by
  have a := f.four (i-2)
  rw [show i-2+1=i-1 by omega,show i-2-1=i-3 by omega,sub_add_cancel,x.v,z,y] at a
  have c := (f.start_coeff x).2.1
  rw [z] at c
  have eq : R+S*t = E*(b+g*t)-g := by
    have h := f.five (i-2)
    rw [show i-2+1=i-1 by omega,show i-2-1=i-3 by omega,sub_add_cancel,
      show i-2+3=i+1 by omega,x.vy,x.first,z,y] at h
    apply mul_right_cancel₀ x.hp
    linear_combination -h + (b+g*t)*a - c
  have h := f.five (i-1)
  rw [show i-1-2=i-3 by omega,show i-1+3=i+2 by omega,show i-1-1=i-2 by omega,
    show i-1+2=i+1 by omega,sub_add_cancel,x.vy,x.vy2,x.second,x.first,z] at h
  refine ⟨eq,?_⟩
  apply mul_right_cancel₀ x.hp
  linear_combination -h + ((b+g*t)^2-t)*c + (b+g*t)*x.base -
    t*H U V (i-1)*eq - (b+g*t)*H U V (i-1)*(f.constants x z).2

lemma five_pivot (x : Head U V b g t i) (z : H U V (i-2) = 0) (y : H U V (i-3) = 0)
    (d : D = 0) (r : R = 0) (ne : g*(b+g*t) ≠ 1) :
    P = b*((b+g*t)^2-t) := by
  let c := b+g*t
  have h3 := f.law.three (i+1)
  rw [add_sub_cancel_right,show i+1+2=i+3 by omega,show i+1+1=i+2 by omega,x.ux,x.vy2,
    x.second,x.first] at h3
  have ht : U i = -t*U (i-2) := by
    apply mul_right_cancel₀ x.act.2
    have h := x.first
    rw [x.pivot,x.base] at h
    linear_combination -h
  rw [ht] at h3
  obtain ⟨a,q⟩ := f.five_start x z y
  rw [r,zero_add] at a
  have h5 := f.five i
  rw [x.u,q,d,r] at h5
  have key : (S*t+g)*(H U V (i+2) - t^3*H U V (i-1)) = 0 := by
    by_cases l : b+g*t = 0
    · rw [a,l]; ring
    have u := x.ux.trans_ne (mul_ne_zero l x.act.1)
    have v := f.law.rightV (i+1) u
    rw [add_sub_cancel_right,show i+1+1=i+2 by omega,x.vy2,x.vy,x.second,x.first] at v
    have e : H U V (i+2) - t^3*H U V (i-1) = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ne) x.act.2)
      linear_combination -v
    rw [e,mul_zero]
  apply mul_right_cancel₀ (mul_ne_zero x.nz x.hp)
  linear_combination -h3 - t*h5 - key - t*c*(c^2-t)*x.base -
    t^3*H U V (i-1)*a - c*t^2*H U V (i-1)*(f.constants x z).2 +
    c*t^2*H U V (i-1)*d

end Frame
end Bajnok.Wang
