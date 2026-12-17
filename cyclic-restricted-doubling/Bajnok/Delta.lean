module

public import Bajnok.Fifth

@[expose] public section

namespace Bajnok.Wang
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g A D E P Q R S t : K} {i : ℤ}
namespace Frame
variable (f : Frame n U V b g A D E P Q R S)
include f

lemma vanish_last (nb : b ≠ 0) (ng : g ≠ 0) (d : D = 0) : E = 0 := by
  obtain ⟨i,t,x,z,y⟩ := f.long ng
  obtain ⟨j,u,w,l,m⟩ := f.flip.long nb
  obtain ⟨a,e⟩ := f.constants x z
  have h := (f.flip.constants w l).1
  obtain ⟨p,r⟩ := f.flip.five_start w l m
  rw [d,zero_mul] at r
  rw [(f.five_start x z y).2,d,zero_mul,zero_add,a] at p
  rw [d,zero_add] at e
  suffices eq : g*(b+g*t) = 1 by
    rw [eq,sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right x.nz
  by_contra ne
  have ut : t*u ≠ 1 := by
    intro c
    have eq : (1 : K) = 0 := by linear_combination e - t*h - b*g*c
    exact one_ne_zero eq
  rw [f.five_pivot x z y d r ne] at p
  apply mul_ne_zero (mul_ne_zero nb (sub_ne_zero.mpr ut)) (sub_ne_zero.mpr ne)
  linear_combination p

lemma delta (nb : b ≠ 0) (ng : g ≠ 0) : D ≠ 0 := by
  intro d
  obtain ⟨i,t,x,z,_⟩ := f.long ng
  obtain ⟨a,e⟩ := f.constants x z
  rw [f.flip.vanish_last ng nb d,eq_comm] at a
  rw [(mul_eq_zero.mp a).resolve_left nb,f.vanish_last nb ng d,d] at e
  simp at e

end Frame
end Bajnok.Wang
