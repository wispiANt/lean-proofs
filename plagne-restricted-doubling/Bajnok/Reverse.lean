module

public import Bajnok.Uniform

@[expose] public section

namespace Bajnok.Wang
open Finset
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g : K}

def rev (U : ℤ → K) (i : ℤ) := U (-i)

lemma revH (U V : ℤ → K) (i : ℤ) : H (rev V) (rev U) i = H U V (-i) := by
  rw [h_def,h_def]
  simp only [rev,show -(i-1) = -i+1 by omega,show -(i+1) = -i-1 by omega]
  ring

lemma revF (U V : ℤ → K) (i j : ℤ) : F (rev V) (rev U) j i = F U V j (-i-j) := by
  simp only [F,rev,show -(i+j) = -i-j by omega,show -(i+j-1) = -i-j+1 by omega,
    show -(i+1) = -i-1 by omega,sub_add_cancel]
  ring

lemma reflect_sum (f : ℤ → K) (p : Function.Periodic f (n : ℤ)) (j : ℤ) :
    total n (fun i => f (-i-j)) = total n f := by
  have aux (z : ℤ) : total n (fun i => f (-i-(z+1))) = total n (fun i => f (-i-z)) := by
    have per : Function.Periodic (fun i => f (-i-(z+1))) (n : ℤ) := by
      intro i
      dsimp
      rw [← p (-(i+n)-(z+1)),show -(i+n)-(z+1)+n= -i-(z+1) by omega]
    rw [← shift_one _ per]
    congr 1
    ext i
    rw [show -(i-1)-(z+1) = -i-z by omega]
  have base : total n (fun i => f (-i-1)) = total n f := by
    unfold total
    rw [← sum_range_reflect (fun i : ℕ => f i) n]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show (↑(n-1-i : ℕ) : ℤ) = -↑i-1+n by omega,p]
  induction j using Int.induction_on with
  | zero => exact (aux 0).symm.trans base
  | succ i ih => exact (aux _).trans ih
  | pred i ih =>
    rw [← aux]
    simpa using ih

lemma reverse (d : BlockData n U V) : BlockData n (rev V) (rev U) := by
  have per {f : ℤ → K} (p : Function.Periodic f (n : ℤ)) :
      Function.Periodic (rev f) (n : ℤ) := by
    intro i
    rw [rev,rev,← p (-(i+n)),show -(i+n)+n= -i by omega]
  refine ⟨per d.vper,per d.uper,by simp [rev,d.gap,d.before],by simp [rev,d.gap],
    fun i => by rw [revF,d.cross],?_,?_⟩
  · obtain ⟨a,nz,h⟩ := d.moment
    refine ⟨a,nz,fun j => ?_⟩
    let f (i : ℤ) := U i * V (i+j)
    have hp : Function.Periodic f (n : ℤ) := by
      intro i
      unfold f
      rw [d.uper _,show i+n+j=i+j+n by omega,d.vper _]
    refine Eq.trans ?_ ((reflect_sum f hp j).trans (h j))
    apply sum_congr rfl
    intro i _
    simp only [f,rev,sub_add_cancel,show -(↑i+j) = -(i : ℤ)-j by omega,mul_comm]
  · intro k
    obtain ⟨w,h⟩ := d.shifts k
    refine ⟨fun t => w (k-1-t),fun i => ?_⟩
    rw [revF,h,← sum_range_reflect (fun t : ℕ => w t * H U V (-i-(k+1)+t+1)) k]
    apply sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    rw [revH,show -i-((k : ℤ)+1)+↑(k-1-t : ℕ)+1 = -(i+t+1) by omega]

lemma reverse_law (l : Law U V b g) : Law (rev V) (rev U) g b := by
  constructor
  · intro i
    simp only [rev,show -(i+1) = -i-1 by omega]
    linear_combination l.prev (-i)
  · intro i
    rw [revH,revH]
    have t := l.three (-i-1)
    rw [sub_add_cancel,show -i-1+2= -i+1 by omega] at t
    simp only [rev,show -(i-1) = -i+1 by omega,show -(i+1) = -i-1 by omega,
      show -(i+2)= -i-1-1 by omega]
    linear_combination t

end Bajnok.Wang
