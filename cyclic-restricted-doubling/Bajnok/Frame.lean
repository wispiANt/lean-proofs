module

public import Bajnok.Reverse

@[expose] public section

namespace Bajnok.Wang
open Finset
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g A D E P Q R S : K}

structure Frame (n : ℕ) (U V : ℤ → K) (b g A D E P Q R S : K) : Prop where
  data : BlockData n U V
  law : Law U V b g
  four : ∀ i, U (i-2)*V (i+2) - U (i-1)*V (i+1) =
    A*H U V (i-1) + D*H U V i + E*H U V (i+1)
  five : ∀ i, U (i-2)*V (i+3) - U (i-1)*V (i+2) =
    P*H U V (i-1) + Q*H U V i + R*H U V (i+1) + S*H U V (i+2)

lemma frame (d : BlockData n U V) : ∃ b g A D E P Q R S, Frame n U V b g A D E P Q R S := by
  obtain ⟨b,g,l⟩ := law d
  obtain ⟨v,h⟩ := d.shifts 3
  obtain ⟨w,f⟩ := d.shifts 4
  refine ⟨b,g,v 0,v 1,v 2,w 0,w 1,w 2,w 3,d,l,?_,?_⟩
  · intro i
    have e := h (i-2)
    norm_num [F,sum_range_succ] at e
    convert e using 1 <;> ring_nf
  · intro i
    have e := f (i-2)
    norm_num [F,sum_range_succ] at e
    convert e using 1 <;> ring_nf

namespace Frame
variable (f : Frame n U V b g A D E P Q R S)
include f

lemma flip : Frame n (rev V) (rev U) g b E D A S R Q P := by
  refine ⟨reverse f.data,reverse_law f.law,?_,?_⟩
  · intro i
    simp only [revH,rev,show -(i-2) = -i+2 by omega,show -(i+2) = -i-2 by omega,
      show -(i-1) = -i+1 by omega,show -(i+1) = -i-1 by omega]
    linear_combination f.four (-i)
  · intro i
    have h := f.five (-i-1)
    rw [sub_add_cancel,show -i-1+2= -i+1 by omega,show -i-1+3= -i+2 by omega] at h
    simp only [revH,rev,show -(i-2) = -i+2 by omega,show -(i+2) = -i-1-1 by omega,
      show -(i-1) = -i+1 by omega,show -(i+1) = -i-1 by omega,show -(i+3) = -i-1-2 by omega]
    linear_combination h

lemma active_pair : ∃ i, Active U V i ∧ Active U V (i+1) := by
  obtain ⟨a,ne,h⟩ := f.data.moment
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero ((h 1).trans_ne ne)
  obtain ⟨x,y⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp ((f.law.cross i).symm.trans_ne nz)
  exact ⟨i,⟨x,v⟩,u,y⟩

lemma zeros_prev {i : ℤ} (h : Active U V i) (p : ¬Active U V (i-1)) :
    U (i-1) = 0 ∧ V (i-1) = 0 := by
  have t := (no_active f.law p).1
  rw [sub_add_cancel] at t
  exact ⟨(mul_eq_zero.mp t).resolve_right h.2,
    (mul_eq_zero.mp ((f.law.prev i).symm.trans t)).resolve_left h.1⟩

lemma lead : ∃ i, Active U V i ∧ ¬Active U V (i-1) ∧ ¬Active U V (i-2) := by
  classical
  obtain ⟨x,h,_⟩ := f.active_pair
  have ex : ∃ j : ℕ, Active U V j := by
    obtain ⟨a,ne,e⟩ := f.data.moment
    obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero ((e 0).trans_ne ne)
    rw [add_zero] at nz
    exact ⟨i,mul_ne_zero_iff.mp nz⟩
  let i := Nat.find ex
  have first : Active U V i := Nat.find_spec ex
  have z (j : ℤ) (l : 0 ≤ j) (u : j < i) : ¬ Active U V j := by
    have := Nat.find_min ex (show j.toNat < Nat.find ex by change _ < i; omega)
    simpa [Int.toNat_of_nonneg l] using this
  have p : i ≠ 0 := fun eq => first.1 (by rw [eq];exact f.data.gap.1)
  have q : i ≠ 1 := fun eq => first.2 (by rw [eq];exact f.data.gap.2.2)
  exact ⟨i,first,z _ (by omega) (by omega),z _ (by omega) (by omega)⟩
end Frame
end Bajnok.Wang
