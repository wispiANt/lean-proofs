module

public import Bajnok.Runs

@[expose] public section

namespace Bajnok.Wang
open Finset
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g k : K} {s t : ℤ} {m r : ℕ}

def X (U : ℤ → K) (s i : ℤ) := U (s+i) / U (s-1)
def Y (V : ℤ → K) (s i : ℤ) := V (s+i) / V (s+1)
def Z (U V : ℤ → K) (s i : ℤ) := H U V (s+i) / H U V s

namespace Uniform
variable (d : Uniform n U V b g k)
include d

lemma normalized (st : Start U V s) :
    X U s 0 = 0 ∧ X U s (-1) = 1 ∧ Y V s 0 = 0 ∧ Y V s 1 = 1 ∧ Z U V s 0 = 1 := by
  obtain ⟨u,v,x,y⟩ := d.opening st
  simp [X,Y,Z,u,v,x,y,st.2,← sub_eq_add_neg]

lemma norm_shape (R : Run U V s m) (j : ℕ) (le : j ≤ m) :
    X U s j = -k*geo k j ∧ Y V s j = geo k j ∧ Z U V s j = k^j := by
  obtain ⟨_,_,a,c⟩ := d.opening R.start
  obtain ⟨_,e,f,h⟩ := d.shape R j le
  unfold X Y Z
  rw [div_eq_iff a,div_eq_iff c,div_eq_iff R.start.2,e,f,h]
  exact ⟨by ring,by ring,by ring⟩

lemma norm_shift (j : ℕ) : ∃ w : ℕ → K, ∀ s, Start U V s → ∀ z : ℤ,
    X U s (z-j-1)*Y V s (z+1) - X U s (z-j)*Y V s z =
    (∑ i ∈ range j, w i * Z U V s (z-j+i)) + w j * Z U V s z := by
  obtain ⟨w,h⟩ := d.data.shifts (j+1)
  refine ⟨w,fun s st z => ?_⟩
  have e := h (s+(z-j-1))
  rw [F,sum_range_succ] at e
  rw [show s+(z-j-1)+(↑(j+1 : ℕ)+1)=s+(z+1) by omega,
    show s+(z-j-1)+1=s+(z-j) by omega,
    show s+(z+1)-1=s+z by omega,show s+(z-j-1)+j+1=s+z by omega] at e
  unfold X Y Z
  rw [div_mul_div_comm,div_mul_div_comm,← sub_div,← d.initial st,e,add_div,div_eq_mul_inv,sum_mul]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [show s+(z-j-1)+i+1=s+(z-j+i) by omega,div_eq_mul_inv,mul_assoc]
  rw [mul_div_assoc]

lemma tail_value (gap : Gap U V r) (st : Start U V s) (j : ℕ) (le : j ≤ r)
    {w : ℕ → K}
    (h : ∀ s, Start U V s → ∀ z : ℤ,
      X U s (z-j-1)*Y V s (z+1) - X U s (z-j)*Y V s z =
      (∑ i ∈ range j, w i * Z U V s (z-j+i)) + w j * Z U V s z) :
    X U s (0-j-1) = w j := by
  have e := h s st 0
  obtain ⟨_,_,a,c,f⟩ := d.normalized st
  have zero : (∑ i ∈ range j, w i * Z U V s (0-j+i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    rw [Z,gap.1 s st _ (by omega) (by omega),zero_div,mul_zero]
  simpa only [zero_add,c,a,f,mul_one,mul_zero,sub_zero,zero] using e

lemma same_prefix {p : ℕ} (gap : Gap U V r) (R : Run U V s m) (T : Run U V t p)
    (mp : m ≤ p) (i : ℤ) (lo : -(r : ℤ)-1 ≤ i) (hi : i ≤ m) :
    X U s i = X U t i ∧ (-(r : ℤ) ≤ i → Z U V s i = Z U V t i) := by
  rcases lt_or_ge i 0 with neg|pos
  · let j := (-i-1).toNat
    obtain ⟨w,h⟩ := d.norm_shift j
    have le : j ≤ r := by unfold j; omega
    have same := (d.tail_value gap R.start j le h).trans (d.tail_value gap T.start j le h).symm
    rw [show 0-(j : ℤ)-1 = i by unfold j; omega] at same
    refine ⟨same,fun l => ?_⟩
    rw [Z,Z,gap.1 s R.start _ (by omega) (by omega),gap.1 t T.start (t+i) (by omega) (by omega),
      zero_div,zero_div]
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
  obtain ⟨a,_,c⟩ := d.norm_shape R j (by omega)
  obtain ⟨a',_,c'⟩ := d.norm_shape T j (by omega)
  exact ⟨a.trans a'.symm,fun _ => c.trans c'.symm⟩

lemma tail_zeros (gap : Gap U V r) (hr : 1 ≤ r) (st : Start U V s) :
    X U s (-(r : ℤ)) = 0 ∧ X U s (-(r : ℤ)-1) = 0 := by
  obtain ⟨t,tt,h⟩ := gap.2
  have z := gap.1 t tt (t-r) le_rfl (by omega)
  have a : ¬Active U V (t-r-1) := fun act => d.after act (by rwa [sub_add_cancel])
  obtain ⟨u,_,_,v⟩ := isolated d.law a h
  rw [sub_add_cancel] at v
  have x : U (t-r) = 0 := by
    by_contra ne
    exact (d.ratio _ ⟨ne,v⟩).1 z
  have aux (j : ℕ) (le : j ≤ r) : X U s (0-j-1) = X U t (0-j-1) := by
    obtain ⟨w,f⟩ := d.norm_shift j
    exact (d.tail_value gap st j le f).trans (d.tail_value gap tt j le f).symm
  have p := aux (r-1) (by omega)
  have q := aux r le_rfl
  rw [show 0-↑(r-1 : ℕ)-1 = -(r : ℤ) by omega] at p
  rw [zero_sub] at q
  rw [p,q,X,X,show t+ -(r : ℤ)=t-r by omega,show t+(-(r : ℤ)-1)=t-r-1 by omega,x,u]
  simp

lemma longer {p : ℕ} (R : Run U V s m) (T : Run U V t p) (lt : m < p) :
    Y V t (m+1) = 1 ∧ Y V t (m+1+1) = b+g*k ∧ Z U V t (m+1) = k := by
  have z := d.end_geo R
  have a := d.end_power R
  obtain ⟨u,_,_,_⟩ := d.shape T m lt.le
  obtain ⟨_,e,f,h⟩ := d.shape T (m+1) lt
  rw [z,sub_zero,mul_one] at u
  simp only [geo_step,z,a,zero_add,mul_one,pow_succ,Nat.cast_succ,← add_assoc] at e f h
  have x := d.law.three (t+m)
  have c := (d.shape T m lt.le).2.1
  rw [z,mul_zero] at c
  have y := (d.shape T m lt.le).2.2.2
  rw [a,mul_one] at y
  rw [u,c,zero_mul,sub_zero,h,y,d.initial T.start] at x
  have nz := (d.opening T.start).2.2
  unfold Y Z
  rw [← add_assoc,← add_assoc,← add_assoc,div_eq_iff nz.2,div_eq_iff nz.2,div_eq_iff T.start.2]
  refine ⟨by rw [f,one_mul],?_,by rw [h,one_mul,mul_comm]⟩
  rw [show t+m+1+1=t+m+2 by omega]
  apply mul_left_cancel₀ nz.1
  linear_combination x

lemma shorter (R : Run U V s m) :
    Y V s (m+1) = 1 ∧ Y V s (m+1+1) = b ∧ Z U V s (m+1) = 0 := by
  have nz := (d.opening R.start).2.2.2
  unfold Y Z
  simp only [← add_assoc,show s+m+1+1=s+m+2 by omega,(d.endpoint R).2.1,d.outgoing R,
    R.stop,zero_div,div_self nz,mul_div_cancel_right₀ _ nz,true_and]

lemma compare {p : ℕ} (gap : Gap U V r) (R : Run U V s m) (T : Run U V t p)
    (lt : m < p) (j : ℕ) (pos : 1 ≤ j) (le : j ≤ r) :
    X U s (-(j : ℤ)-1) = g*X U s (m-j) := by
  obtain ⟨w,h⟩ := d.norm_shift j
  have a := h s R.start (m+1)
  have c := h t T.start (m+1)
  have sum : (∑ i ∈ range j, w i * Z U V s (m+1-j+i)) =
      ∑ i ∈ range j, w i * Z U V t (m+1-j+i) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [(d.same_prefix gap R T lt.le _ (by omega) (by omega)).2 (by omega)]
  obtain ⟨s1,s2,s3⟩ := d.shorter R
  obtain ⟨t1,t2,t3⟩ := d.longer R T lt
  have val := d.tail_value gap R.start j le h
  rw [zero_sub] at val
  rw [s1,s2,s3,sum,show (m : ℤ)+1-j-1=m-j by omega] at a
  rw [t1,t2,t3,show (m : ℤ)+1-j-1=m-j by omega,
    ← (d.same_prefix gap R T lt.le (m-j) (by omega) (by omega)).1,
    ← (d.same_prefix gap R T lt.le (m+1-j) (by omega) (by omega)).1] at c
  rw [val]
  apply mul_right_cancel₀ d.nz
  linear_combination a - c

lemma length_le {p : ℕ} (gap : Gap U V r) (hr : 1 ≤ r)
    (R : Run U V s m) (T : Run U V t p) : p ≤ m := by
  by_contra! lt
  have pos := d.normalized R.start
  have nonzero (j : ℕ) (le : j ≤ r) : X U s (-(j : ℤ)) = 0 → X U s (-(j : ℤ)-1) ≠ 0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro a c
      have bound : 2 ≤ j := by
        by_contra! l
        rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp [pos.2.1] at a c
      have eq := d.compare gap R T lt j (by omega) le
      have eq' := d.compare gap R T lt (j-1) (by omega) (by omega)
      rw [show -↑(j-1 : ℕ)-1 = -(j : ℤ) by omega] at eq'
      have l := (mul_eq_zero.mp (eq.symm.trans c)).resolve_left d.gamma
      have u := (mul_eq_zero.mp (eq'.symm.trans a)).resolve_left d.gamma
      by_cases bnd : j ≤ m+1
      · have h := R.inside (s+(m-↑(j-1 : ℕ))) (by omega) (by omega)
        have z := (d.opening R.start).2.2.1
        rw [X,div_eq_zero_iff] at l u
        apply h
        rw [h_def,show s+(m-↑(j-1 : ℕ))-1=s+(m-j) by omega,
          l.resolve_right z,u.resolve_right z,zero_mul,zero_mul,sub_zero]
      · let i := j-m-1
        rw [show (m : ℤ)-j = -(i : ℤ)-1 by unfold i; omega] at l
        rw [show (m : ℤ)-↑(j-1 : ℕ) = -(i : ℤ) by unfold i; omega] at u
        exact ih i (by unfold i; omega) (by unfold i; omega) u l
  obtain ⟨a,c⟩ := d.tail_zeros gap hr R.start
  exact nonzero r le_rfl a c

lemma equal_length [NeZero n] {p : ℕ} (R : Run U V s m) (T : Run U V t p) : m = p := by
  obtain ⟨r,hr,h⟩ := min_gap d.data
  exact le_antisymm (d.length_le h hr T R) (d.length_le h hr R T)

end Uniform
end
end Bajnok.Wang
#print axioms Bajnok.Wang.Uniform.equal_length
