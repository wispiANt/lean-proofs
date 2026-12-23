module

public import Bajnok.Ratio

@[expose] public section

namespace Bajnok.Wang
open Finset
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g k : K} {s : ℤ} {m : ℕ}

def Start (U V : ℤ → K) (s : ℤ) := H U V (s-1) = 0 ∧ H U V s ≠ 0

structure Run (U V : ℤ → K) (s : ℤ) (m : ℕ) : Prop where
  start : Start U V s
  inside : ∀ i, s ≤ i → i ≤ s + m → H U V i ≠ 0
  stop : H U V (s+m+1) = 0

def geo (k : K) (j : ℕ) := ∑ i ∈ range j, k^i

@[simp] lemma geo_zero : geo k 0 = 0 := by simp [geo]
lemma geo_step (k : K) (j : ℕ) : geo k (j+1) = geo k j + k^j := sum_range_succ _ _
lemma geo_step' (k : K) (j : ℕ) : geo k (j+1) = 1 + k*geo k j := by
  rw [geo_step]
  have h : geo k j*(k-1) = k^j-1 := geom_sum_mul k j
  linear_combination -h

namespace Uniform
variable (d : Uniform n U V b g k)
include d

lemma opening (st : Start U V s) :
    U s = 0 ∧ V s = 0 ∧ U (s-1) ≠ 0 ∧ V (s+1) ≠ 0 :=
  isolated d.law (fun h => d.prior h st.1) st.2

lemma closing (r : Run U V s m) :
    U (s+m) = 0 ∧ V (s+m) = 0 ∧ U (s+m-1) ≠ 0 ∧ V (s+m+1) ≠ 0 :=
  isolated d.law (fun h => d.after h r.stop) (r.inside _ (by omega) le_rfl)

lemma initial (st : Start U V s) : H U V s = U (s-1)*V (s+1) := by
  rw [h_def,(d.opening st).1,zero_mul,sub_zero]

lemma diffV {i : ℤ} (h : H U V i ≠ 0) (hn : H U V (i+1) ≠ 0) :
    (k*U (i-1)-U i)*(V (i+1)-V i) = k*H U V i := by
  have a := d.law.cross i
  rw [(d.move h hn).1] at a
  rw [h_def]
  linear_combination -a

lemma shape (r : Run U V s m) (j : ℕ) (sj : j ≤ m) :
    U (s+j-1) = U (s-1)*(1-geo k j) ∧ U (s+j) = -k*U (s-1)*geo k j ∧
    V (s+j) = V (s+1)*geo k j ∧ H U V (s+j) = H U V s*k^j := by
  induction j with
  | zero => simp [(d.opening r.start).1,(d.opening r.start).2.1]
  | succ j ih =>
    obtain ⟨a,c,e,f⟩ := ih (by omega)
    have h := r.inside (s+j) (by omega) (by omega)
    have hn := r.inside (s+j+1) (by omega) (by omega)
    obtain ⟨l,t⟩ := d.move h hn
    have diff := d.diffV h hn
    have z := (d.opening r.start).2.2.1
    simp only [Nat.cast_succ,← add_assoc,add_sub_cancel_right]
    refine ⟨?_,?_,?_,?_⟩
    · rw [c,geo_step']; ring
    · rw [l,a,c,geo_step']; ring
    · rw [a,c,e,f,d.initial r.start] at diff
      rw [geo_step]
      apply mul_left_cancel₀ (mul_ne_zero d.nz z)
      linear_combination diff
    · rw [t,f,pow_succ]; ring

lemma end_geo (r : Run U V s m) : geo k m = 0 := by
  have e := (d.shape r m le_rfl).2.1
  rw [(d.closing r).1,eq_comm] at e
  exact (mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr d.nz) (d.opening r.start).2.2.1)

lemma end_power (r : Run U V s m) : k^m = 1 := by
  have e := (geo_step k m).symm.trans (geo_step' k m)
  simpa [d.end_geo r] using e

lemma endpoint (r : Run U V s m) :
    U (s+m-1) = U (s-1) ∧ V (s+m+1) = V (s+1) ∧ H U V (s+m) = H U V s := by
  obtain ⟨a,_,_,e⟩ := d.shape r m le_rfl
  rw [d.end_geo r,sub_zero,mul_one] at a
  rw [d.end_power r,mul_one] at e
  refine ⟨a,?_,e⟩
  rw [d.initial r.start,h_def,(d.closing r).1,zero_mul,sub_zero,a] at e
  exact mul_left_cancel₀ (d.opening r.start).2.2.1 e

lemma outgoing (r : Run U V s m) : V (s+m+2) = b*V (s+1) := by
  have t := d.law.three (s+m)
  obtain ⟨a,_,c⟩ := d.endpoint r
  rw [a,c,d.initial r.start,(d.closing r).1,zero_mul,sub_zero,r.stop,mul_zero,add_zero] at t
  apply mul_left_cancel₀ (d.opening r.start).2.2.1
  linear_combination t

end Uniform
end Bajnok.Wang
