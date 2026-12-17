module

public import Bajnok.Local

@[expose] public section

namespace Bajnok.Wang
open Finset
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g k : K}

def Active (U V : ℤ → K) (i : ℤ) := U i ≠ 0 ∧ V i ≠ 0

def Ratio (U V : ℤ → K) (k : K) :=
  ∀ i, Active U V i → H U V i ≠ 0 ∧ H U V i = k*H U V (i-1) ∧ H U V (i+1) = k*H U V i

lemma no_active (l : Law U V b g) {i : ℤ} (h : ¬Active U V i) :
    U i * V (i+1) = 0 ∧ U i * V i = 0 ∧ U i * V (i-1) = 0 := by
  unfold Active at h
  by_cases e : U i = 0
  · simp [e]
  have z : V i = 0 := not_ne_iff.mp (fun v => h ⟨e,v⟩)
  rw [l.cross,← l.prev,z]
  simp

lemma isolated (l : Law U V b g) {i : ℤ} (h : ¬Active U V i) (hi : H U V i ≠ 0) :
    U i = 0 ∧ V i = 0 ∧ U (i-1) ≠ 0 ∧ V (i+1) ≠ 0 := by
  obtain ⟨a,c,f⟩ := no_active l h
  rw [h_def,c,sub_zero] at hi
  obtain ⟨x,y⟩ := mul_ne_zero_iff.mp hi
  exact ⟨(mul_eq_zero.mp a).resolve_right y,
    (mul_eq_zero.mp ((l.prev _).trans f)).resolve_left x,x,y⟩

lemma coefficient (d : BlockData n U V) (l : Law U V b g) (r : Ratio U V k) :
    b+g*k = 1+k := by
  have eq (i : ℤ) : U i * V (i+1) + k * (U i * V (i+(-1))) = (b+g*k)*(U i * V i) := by
    rw [← sub_eq_add_neg]
    by_cases h : Active U V i
    · obtain ⟨ne,_,e⟩ := r i h
      have t := l.rightV i h.1
      rw [e,← mul_assoc] at t
      have p := mul_right_cancel₀ ne t
      linear_combination U i * p
    obtain ⟨a,c,f⟩ := no_active l h
    rw [a,c,f]; ring
  obtain ⟨w,nz,m⟩ := d.moment
  have sum := sum_congr (s₁ := range n) rfl (fun i _ => eq i)
  have s := m 0
  simp only [add_zero] at s
  rw [sum_add_distrib,← mul_sum,← mul_sum,m 1,m (-1),s] at sum
  apply mul_right_cancel₀ nz
  linear_combination -sum

lemma next_active {i : ℤ} (ui : U i = 0)
    (hn : H U V (i+1) ≠ 0) : Active U V (i+1) := by
  simpa [h_def,ui,Active] using hn

structure Uniform (n : ℕ) (U V : ℤ → K) (b g k : K) : Prop where
  data : BlockData n U V
  law : Law U V b g
  ratio : Ratio U V k
  nz : k ≠ 0
  gamma : g ≠ 0

namespace Uniform
variable (d : Uniform n U V b g k)
include d

lemma prior {i : ℤ} (h : Active U V i) : H U V (i-1) ≠ 0 := by
  obtain ⟨ne,e,_⟩ := d.ratio i h
  exact (mul_ne_zero_iff.mp (e.symm.trans_ne ne)).2

lemma after {i : ℤ} (h : Active U V i) : H U V (i+1) ≠ 0 := by
  obtain ⟨ne,_,e⟩ := d.ratio i h
  exact e.trans_ne (mul_ne_zero d.nz ne)

lemma relation {i : ℤ} (h : Active U V i) :
    U (i+1) = (1+k)*U i-k*U (i-1) ∧ V (i+1) = (1+k)*V i-k*V (i-1) := by
  obtain ⟨ne,_,e⟩ := d.ratio i h
  have aux (X : ℤ → K) (p : (X (i+1)-b*X i)*H U V i =
      (g*X i-X (i-1))*H U V (i+1)) : X (i+1) = (1+k)*X i-k*X (i-1) := by
    rw [e,← mul_assoc] at p
    rw [← coefficient d.data d.law d.ratio]
    linear_combination mul_right_cancel₀ ne p
  exact ⟨aux U (d.law.rightU _),aux V (d.law.rightV _ h.1)⟩

lemma move {i : ℤ} (h : H U V i ≠ 0) (hn : H U V (i+1) ≠ 0) :
    U (i+1) = (1+k)*U i-k*U (i-1) ∧ H U V (i+1) = k * H U V i := by
  by_cases act : Active U V i
  · exact ⟨(d.relation act).1,(d.ratio i act).2.2⟩
  obtain ⟨ui,_,_,v⟩ := isolated d.law act h
  have e := (d.ratio _ (next_active ui hn)).2.1
  rw [add_sub_cancel_right] at e
  refine ⟨?_,e⟩
  rw [h_def,h_def,add_sub_cancel_right,ui,zero_mul,zero_sub,zero_mul,sub_zero] at e
  rw [ui]
  apply mul_right_cancel₀ v
  linear_combination -e

end Uniform
end Bajnok.Wang
