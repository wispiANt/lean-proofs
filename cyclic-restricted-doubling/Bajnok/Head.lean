module

public import Bajnok.Frame

@[expose] public section

namespace Bajnok.Wang
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g A D E P Q R S t : K} {i : ℤ}

structure Head (U V : ℤ → K) (b g t : K) (i : ℤ) : Prop where
  act : Active U V i
  u : U (i-1) = 0
  v : V (i-1) = 0
  nz : t ≠ 0
  hp : H U V (i-1) ≠ 0
  base : H U V (i-1) = U (i-2) * V i
  pivot : H U V i = -(U i * V i)
  first : H U V i = t * H U V (i-1)
  second : H U V (i+1) = t * H U V i
  ux : U (i+1) = (b+g*t)*U i
  vy : V (i+1) = (b+g*t)*V i
  vy2 : V (i+2) = ((b+g*t)^2-t)*V i

namespace Frame
variable (f : Frame n U V b g A D E P Q R S)
include f

lemma head (ng : g ≠ 0) (a : Active U V i) (p : ¬Active U V (i-1)) :
    ∃ t, Head U V b g t i := by
  obtain ⟨u,v⟩ := f.zeros_prev a p
  have e : H U V i = -(U i * V i) := by rw [h_def,u,zero_mul,zero_sub]
  have hi : H U V i ≠ 0 := e.trans_ne (neg_ne_zero.mpr (mul_ne_zero a.1 a.2))
  have l := f.law.leftU i a.2
  have h := f.law.rightU i
  rw [u,sub_zero] at l h
  have hp := (mul_ne_zero_iff.mp (l.trans_ne (mul_ne_zero (mul_ne_zero ng a.1) hi))).2
  have base : H U V (i-1) = U (i-2)*V i := by
    rw [h_def,sub_add_cancel,u,zero_mul,sub_zero,show i-1-1=i-2 by omega]
  let t := H U V i / H U V (i-1)
  have r : H U V i = t*H U V (i-1) := (div_mul_cancel₀ _ hp).symm
  have ux : U (i+1) = (b+g*t)*U i := by
    apply mul_right_cancel₀ hp
    linear_combination l + g * U i * r
  have vy : V (i+1) = (b+g*t)*V i := by
    apply mul_left_cancel₀ a.1
    linear_combination f.law.cross i + V i * ux
  have sc : H U V (i+1) = t*H U V i := by
    apply mul_left_cancel₀ (mul_ne_zero ng a.1)
    linear_combination -h + H U V i * ux
  refine ⟨t,a,u,v,div_ne_zero hi hp,hp,base,e,r,sc,ux,vy,?_⟩
  rw [h_def U V (i+1),add_sub_cancel_right,show i+1+1=i+2 by omega,ux,vy,e] at sc
  apply mul_left_cancel₀ a.1
  linear_combination sc

lemma long (ng : g ≠ 0) : ∃ i t, Head U V b g t i ∧ H U V (i-2) = 0 ∧ H U V (i-3) = 0 := by
  obtain ⟨i,a,p,q⟩ := f.lead
  obtain ⟨t,x⟩ := f.head ng a p
  have nz := (mul_ne_zero_iff.mp (x.base.symm.trans_ne x.hp)).1
  have v : V (i-2) = 0 := not_ne_iff.mp fun h => q ⟨nz,h⟩
  have w := f.law.prev (i-2)
  rw [v,mul_zero,eq_comm,show i-2-1=i-3 by omega] at w
  have y := (mul_eq_zero.mp w).resolve_left nz
  refine ⟨i,t,x,?_,?_⟩
  · rw [h_def,show i-2+1=i-1 by omega,x.v,v,mul_zero,mul_zero,sub_zero]
  · rw [h_def,show i-3+1=i-2 by omega,v,y,mul_zero,mul_zero,sub_zero]

lemma start_coeff (x : Head U V b g t i) :
    A + D*t + E*t^2 = (b+g*t)^2-t ∧
    U (i-3) * V i = b * H U V (i-2) + g*H U V (i-1) ∧
    (b*H U V (i-2)+g*H U V (i-1))*(b+g*t)-H U V (i-1) =
      A*H U V (i-2)+(D+E*t)*H U V (i-1) := by
  have a := f.law.three (i-2)
  rw [show i-2-1=i-3 by omega,sub_add_cancel,show i-2+1=i-1 by omega,x.v,mul_zero,sub_zero] at a
  refine ⟨?_,a,?_⟩
  · have h := f.four i
    rw [x.u,zero_mul,sub_zero,x.vy2,x.second,x.first] at h
    apply mul_right_cancel₀ x.hp
    rw [x.base] at h ⊢
    linear_combination -h
  have h := f.four (i-1)
  rw [show i-1-2=i-3 by omega,show i-1+2=i+1 by omega,show i-1-1=i-2 by omega,
    sub_add_cancel,x.vy,← x.base,x.first] at h
  linear_combination h - (b+g*t) * a

lemma constants (x : Head U V b g t i) (z : H U V (i-2) = 0) :
    A = b*(b+g*t) ∧ D+E*t = g*(b+g*t)-1 := by
  obtain ⟨a,_,c⟩ := f.start_coeff x
  have eq : D+E*t = g*(b+g*t)-1 := by
    rw [z] at c
    apply mul_right_cancel₀ x.hp
    linear_combination -c
  exact ⟨by linear_combination a - t*eq,eq⟩

end Frame
end Bajnok.Wang
