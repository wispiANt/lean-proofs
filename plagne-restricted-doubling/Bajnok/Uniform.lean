module

public import Bajnok.Compare

@[expose] public section

namespace Bajnok.Wang
open Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g k : K} {s : ℤ} {m : ℕ}

def total (n : ℕ) (f : ℤ → K) := ∑ i ∈ range n, f i

lemma shift_one (f : ℤ → K) (p : Function.Periodic f (n : ℤ)) :
    total n (fun i => f (i-1)) = total n f := by
  let a (j : ℕ) := f (j-1)
  have e := (sum_range_succ a n).symm.trans (sum_range_succ' a n)
  have z : f (n-1) = f (-1) := by rw [show (n : ℤ)-1 = -1+n by omega,p]
  simp only [a,Nat.cast_zero,zero_sub,Nat.cast_succ,add_sub_cancel_right,z] at e
  exact add_right_cancel e

lemma shift_total (f : ℤ → K) (p : Function.Periodic f (n : ℤ)) (j : ℕ) :
    total n (fun i => f (i-j)) = total n f := by
  induction j with
  | zero => simp
  | succ j ih =>
    have per : Function.Periodic (fun i => f (i-j)) (n : ℤ) := by
      intro i; dsimp; rw [show i+n-j=i-j+n by omega,p]
    rw [← ih,← shift_one _ per]
    congr 1
    ext i
    rw [show i-↑(j+1 : ℕ)=i-1-j by omega]

lemma sumH (d : BlockData n U V) : total n (H U V) = 0 := by
  obtain ⟨a,_,h⟩ := d.moment
  have p : Function.Periodic (fun i => U i * V (i+2)) (n : ℤ) := by
    intro i
    dsimp
    rw [d.uper _,show i+n+2 = i+2+n by omega,d.vper _]
  have e := shift_one _ p
  simp only [total,show ∀ i : ℤ, i-1+2=i+1 by intro; omega] at e
  have z := h 0
  simp only [add_zero] at z
  unfold total
  simp_rw [h_def]
  rw [sum_sub_distrib,e,h 2,z,sub_self]

def pulse (U V : ℤ → K) (i : ℤ) : K := if Start U V i then H U V i else 0

lemma pulse_period (d : BlockData n U V) : Function.Periodic (pulse U V) (n : ℤ) := by
  intro i
  unfold pulse Start
  rw [show i+n-1=i-1+n by omega,hperiod d _,hperiod d _]

namespace Uniform
variable [NeZero n] (d : Uniform n U V b g k)
include d

lemma starts (R : Run U V s m) {t : ℤ} (st : Start U V t) : Run U V t m := by
  obtain ⟨a,p,T,le,hi⟩ := run_at d.data t st.2
  have e : a = t := by
    by_contra ne
    exact T.inside (t-1) (by omega) (by omega) st.1
  rwa [d.equal_length R T,← e]

lemma template (R : Run U V s m) (f : ℤ → K) (coef : ℕ → K)
    (zero : ∀ i, H U V i = 0 → f i = 0)
    (shape : ∀ t, Run U V t m → ∀ j : ℕ, j ≤ m → f (t+j) = coef j * H U V t) :
    total n f = (∑ j ∈ range (m+1), coef j) * total n (pulse U V) := by
  have point (i : ℤ) : f i = ∑ j ∈ range (m+1), coef j * pulse U V (i-j) := by
    by_cases hz : H U V i = 0
    · rw [zero i hz]
      symm
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      have no : ¬ Start U V (i-j) := fun h =>
        (d.starts R h).inside i (by omega) (by omega) hz
      simp [pulse,no]
    obtain ⟨t,p,T,lo,hi⟩ := run_at d.data i hz
    obtain rfl := d.equal_length R T
    let j := (i-t).toNat
    have ej : i = t+j := by unfold j; omega
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · rw [show i-j=t by omega,pulse,ite_eq_left T.start]
      exact (congrArg f ej).trans (shape t T j (by omega))
    intro l hl ne
    have := mem_range.mp hl
    have no : ¬Start U V (i-l) := by
      intro a
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact T.inside (i-l-1) (by omega) (by omega) a.1
      · exact (d.starts R a).inside (t-1) (by omega) (by omega) T.start.1
    simp [pulse,no]
  unfold total
  simp_rw [point]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  exact congrArg (coef j * ·) (shift_total _ (pulse_period d.data) j)

theorem impossible : False := by
  obtain ⟨x,hx⟩ := hnz d.data
  obtain ⟨s,m,R,_,_⟩ := run_at d.data x hx
  have h := d.template R (H U V) (fun j => k^j) (fun _ e => e) (by
    intro t T j le
    rw [(d.shape T j le).2.2.2,mul_comm])
  have e : (∑ j ∈ range (m+1), k^j) = 1 := by
    change geo k (m+1) = 1
    rw [geo_step',d.end_geo R,mul_zero,add_zero]
  rw [sumH d.data,e,one_mul] at h
  have q := d.template R (fun i => U i * V i) (fun j => -k*geo k j^2) (by
    intro i z
    exact (no_active d.law (fun a => (d.ratio _ a).1 z)).2.1) (by
    intro t T j le
    obtain ⟨_,a,c,_⟩ := d.shape T j le
    rw [a,c,d.initial T.start]; ring)
  rw [← h,mul_zero] at q
  obtain ⟨a,ne,eq⟩ := d.data.moment
  apply ne
  rw [← eq 0]
  simpa only [total,add_zero] using q

end Uniform
end
end Bajnok.Wang
#print axioms Bajnok.Wang.Uniform.impossible
