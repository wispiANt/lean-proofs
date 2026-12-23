module

public import Bajnok.Shape

@[expose] public section

namespace Bajnok.Wang
open Finset
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g k : K} {s : ℤ} {m : ℕ}

lemma hperiod (d : BlockData n U V) : Function.Periodic (H U V) (n : ℤ) := by
  intro i
  rw [h_def,h_def,show i+n-1=i-1+n by omega,show i+n+1=i+1+n by omega,
    d.uper _,d.uper _,d.vper _,d.vper _]

lemma hzero (d : BlockData n U V) : H U V 0 = 0 := by
  simp [h_def,d.gap.1,d.gap.2.2]

lemma hnz (d : BlockData n U V) : ∃ i, H U V i ≠ 0 := by
  obtain ⟨a,h,e⟩ := d.moment
  apply first_active d.gap.1 _ d.cross (n := n)
  simpa using (e 0).trans_ne h

lemma run_at [NeZero n] (d : BlockData n U V) (x : ℤ) (hx : H U V x ≠ 0) :
    ∃ s m, Run U V s m ∧ s ≤ x ∧ x ≤ s+m := by
  classical
  have zero (j : ℤ) : H U V (j*n) = 0 := by
    simpa [hzero d] using (hperiod d).int_mul j 0
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast NeZero.pos n
  have L : ∃ j : ℕ, H U V (x-j-1) = 0 := by
    have e : min (x-1) 0*n ≤ x-1 := by nlinarith [min_le_left (x-1) 0,min_le_right (x-1) 0]
    refine ⟨(x-1-min (x-1) 0*n).toNat,?_⟩
    convert zero (min (x-1) 0) using 2; omega
  have R : ∃ j : ℕ, H U V (x+j+1) = 0 := by
    have e : x+1 ≤ max (x+1) 0*n := by nlinarith [le_max_left (x+1) 0,le_max_right (x+1) 0]
    refine ⟨(max (x+1) 0*n-x-1).toNat,?_⟩
    convert zero (max (x+1) 0) using 2; omega
  let s := x - Nat.find L
  let m := Nat.find L + Nat.find R
  have eq : s+m = x+Nat.find R := by unfold s m; omega
  have inside (i : ℤ) (l : s ≤ i) (r : i ≤ s+m) : H U V i ≠ 0 := by
    rcases lt_trichotomy i x with a|a|a
    · have h := Nat.find_min L (show (x-i-1).toNat < Nat.find L by unfold s at l; omega)
      rwa [show x-↑(x-i-1).toNat-1=i by omega] at h
    · exact a.symm ▸ hx
    · have h := Nat.find_min R (show (i-x-1).toNat < Nat.find R by omega)
      rwa [show x+↑(i-x-1).toNat+1=i by omega] at h
  exact ⟨s,m,⟨⟨Nat.find_spec L,inside _ le_rfl (by omega)⟩,inside,
    by rw [eq]; exact Nat.find_spec R⟩,by unfold s; omega,by omega⟩

def Gap (U V : ℤ → K) (r : ℕ) :=
  (∀ s, Start U V s → ∀ i, s-r ≤ i → i < s → H U V i = 0) ∧
  ∃ s, Start U V s ∧ H U V (s-r-1) ≠ 0

lemma min_gap [NeZero n] (d : BlockData n U V) : ∃ r : ℕ, 1 ≤ r ∧ Gap U V r := by
  classical
  obtain ⟨x,hx⟩ := hnz d
  obtain ⟨s,m,R,_,_⟩ := run_at d x hx
  have ex : ∃ r : ℕ, ∃ i, Start U V i ∧ H U V (i-r-1) ≠ 0 := by
    refine ⟨n-1,s,R.start,?_⟩
    have h := (hperiod d) (s-↑(n-1 : ℕ)-1)
    have := NeZero.pos n
    rw [← h,show s-↑(n-1 : ℕ)-1+n=s by omega]
    exact R.start.2
  let r := Nat.find ex
  obtain ⟨t,st,h⟩ := Nat.find_spec ex
  refine ⟨r,?_,?_,t,st,h⟩
  · by_contra! z
    have eq : Nat.find ex = 0 := by change r = 0; omega
    simp [eq,st.1] at h
  · intro y hy i a c
    by_contra ne
    have lt : (y-i-1).toNat < Nat.find ex := by change _ < r; omega
    exact Nat.find_min ex lt ⟨y,hy,by rwa [show y-↑(y-i-1).toNat-1 = i by omega]⟩

end Bajnok.Wang
