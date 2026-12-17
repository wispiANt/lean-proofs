module

public import Bajnok.Single

@[expose] public section

namespace Bajnok.Wang
variable {K : Type*} [Field K] {n : ℕ} [NeZero n] {U V : ℤ → K}
    {g E P Q R S t : K} {i : ℤ}

/-- A second-order recurrence tested against both consecutive values of V. -/
def Degenerate (U V : ℤ → K) : Prop :=
  ∃ c t : K, ∀ i, (U (i+1)-c*U i+t*U (i-1))*V i = 0 ∧
    (U (i+1)-c*U i+t*U (i-1))*V (i+1) = 0

namespace Frame
variable (f : Frame n U V 0 g 0 0 E P Q R S)
include f

lemma first_ratio (ng : g ≠ 0) (e : E*t = g*(0+g*t)-1) :
    ∀ i, Active U V i → H U V i = t*H U V (i-1) := by
  apply induction_two f.data
  intro i act prev _
  by_cases h : Active U V (i-1)
  · have r := f.law.rightU (i-1)
    have l := f.law.leftU (i-1) h.2
    rw [sub_add_cancel,zero_mul,sub_zero] at l r
    have hi := regular f.data f.law (i-1) h.1 h.2
    have a : U i = (g*U (i-1)-U (i-1-1))*t := by
      have z := prev h
      have nz := (mul_ne_zero_iff.mp (z.symm.trans_ne hi)).2
      rw [z,← mul_assoc] at l
      exact mul_right_cancel₀ nz l
    have nz : g*U (i-1)-U (i-1-1) ≠ 0 := (mul_ne_zero_iff.mp (a.symm.trans_ne act.1)).1
    apply mul_left_cancel₀ nz
    rw [a] at r
    linear_combination -r
  obtain ⟨q,x⟩ := f.head ng act h
  have a := (f.start_coeff x).1
  have u : E*q = g*(0+g*q)-1 := by
    apply mul_right_cancel₀ x.nz
    linear_combination a
  have ne : E-g^2 ≠ 0 := by
    intro z
    apply one_ne_zero (α := K)
    linear_combination e - t*z
  have eq : q = t := by
    apply mul_left_cancel₀ ne
    linear_combination u-e
  rw [x.first,eq]

omit [NeZero n] in
lemma isolated_next (h : ¬Active U V i) (z : H U V i ≠ 0) : Active U V (i+1) := by
  obtain ⟨u,_,a,c⟩ := isolated f.law h z
  by_contra ne
  have e : H U V (i+1) = 0 := by
    rw [h_def,add_sub_cancel_right,u,zero_mul,(no_active f.law ne).2.1,sub_zero]
  have r := f.law.three i
  rw [e,u,zero_mul,sub_zero,zero_mul,mul_zero,add_zero] at r
  have v := (mul_eq_zero.mp r).resolve_left a
  have q := f.four i
  rw [e,v,mul_zero,zero_mul,zero_mul,mul_zero,add_zero,add_zero,zero_sub,neg_eq_zero] at q
  exact mul_ne_zero a c q

lemma last_case (ng : g ≠ 0) : Degenerate U V := by
  obtain ⟨s,t,y,z,_⟩ := f.long ng
  have e := (f.constants y z).2
  rw [zero_add] at e
  have rat := f.first_ratio ng e
  refine ⟨g*t,t,fun i => ?_⟩
  by_cases act : Active U V i
  · have h := f.law.leftU i act.2
    have a := rat i act
    have ne := (mul_ne_zero_iff.mp
      (a.symm.trans_ne (regular f.data f.law i act.1 act.2))).2
    rw [zero_mul,sub_zero,a,← mul_assoc] at h
    have b : U (i+1) - g*t*U i + t*U (i-1) = 0 := by
      linear_combination mul_right_cancel₀ ne h
    rw [b,zero_mul,zero_mul]
    trivial
  obtain ⟨r,q,p⟩ := no_active f.law act
  have a := (f.law.prev i).trans p
  have b := (f.law.cross i).symm.trans r
  have h : U (i+1)*V (i+1) = -t*H U V i := by
    by_cases nxt : Active U V (i+1)
    · have u := (mul_eq_zero.mp r).resolve_right nxt.2
      have l := rat (i+1) nxt
      rw [h_def,add_sub_cancel_right,u,zero_mul,zero_sub] at l
      linear_combination -l
    have z : H U V i = 0 := by
      by_contra ne
      exact nxt (f.isolated_next act ne)
    rw [z,mul_zero,(no_active f.law nxt).2.1]
  constructor
  · linear_combination b - g*t*q + t*a
  rw [h_def,q,sub_zero] at h
  linear_combination h - g*t*r

end Frame

lemma oriented {b A D : K} (f : Frame n U V b g A D E P Q R S) (ng : g ≠ 0) :
    Degenerate U V := by
  by_cases nz : b = 0
  · subst b
    obtain ⟨i,t,x,z,_⟩ := f.long ng
    have a := (f.constants x z).1
    rw [zero_mul] at a
    subst A
    by_cases d : D = 0
    · subst D; exact f.last_case ng
    exact (f.single ng d).elim
  exact (f.both nz ng).elim

theorem dichotomy (d : BlockData n U V) :
    Degenerate U V ∨ Degenerate (rev V) (rev U) := by
  obtain ⟨b,g,A,D,E,P,Q,R,S,f⟩ := frame d
  by_cases ng : g = 0
  · exact Or.inr (oriented f.flip (fun z => f.not_both_zero z ng))
  exact Or.inl (oriented f ng)

end Bajnok.Wang
#print axioms Bajnok.Wang.dichotomy
