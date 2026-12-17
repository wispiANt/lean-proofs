module

public import Bajnok.Step

@[expose] public section

namespace Bajnok.Wang
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g A D E P Q R S t : K} {i : ℤ}

lemma gap_eq {q : K} (par : Params b g A D E t)
    (a : A + D*q + E*q^2 = (b+g*q)^2-q)
    (e : (b+g*t)*(b+g*q)-t = A+(D+E*q)*t)
    (nb : b ≠ 0) (ng : g ≠ 0) : q = t := by
  have h := par.d
  rw [par.a] at a e
  have u : (D+1)*(q-t) = 0 := by linear_combination e + q*h
  by_contra ne
  have z := (mul_eq_zero.mp u).resolve_right (sub_ne_zero.mpr ne)
  apply mul_ne_zero (mul_ne_zero nb ng) (pow_ne_zero 2 (sub_ne_zero.mpr ne))
  linear_combination t*a - q^2*h + (q^2-t*q)*z

lemma induction_two [NeZero n] (d : BlockData n U V) (p : ℤ → Prop)
    (step : ∀ i, Active U V i → (Active U V (i-1) → p (i-1)) →
      (Active U V (i-2) → p (i-2)) → p i) :
    ∀ i, Active U V i → p i := by
  intro i
  let j := min i 0 * (n : ℤ)
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast NeZero.pos n
  have le : j ≤ i := by unfold j; nlinarith [min_le_left i 0,min_le_right i 0]
  have a : V j = 0 := by simpa [j,d.gap.2.1] using d.vper.int_mul (min i 0) 0
  have c : U (j-1) = 0 := by
    rw [show j-1= -1+j by omega]
    exact (d.uper.int_mul (min i 0) (-1)).trans d.before
  suffices aux : (Active U V i → p i) ∧ (Active U V (i-1) → p (i-1)) from aux.1
  induction i, le using forward with
  | base => exact ⟨fun h => (h.2 a).elim,fun h => (h.1 c).elim⟩
  | succ i _ ih =>
    rw [add_sub_cancel_right]
    refine ⟨fun h => step _ h ?_ ?_,ih.1⟩
    · simpa using ih.1
    · rw [show i+1-2=i-1 by omega];exact ih.2

namespace Frame
variable (f : Frame n U V b g A D E P Q R S)
include f

theorem both [NeZero n] (nb : b ≠ 0) (ng : g ≠ 0) : False := by
  obtain ⟨s,t,y,z,_⟩ := f.long ng
  obtain ⟨a,c⟩ := f.constants y z
  have par : Params b g A D E t := ⟨y.nz,a,c⟩
  have nd := f.delta nb ng
  apply Uniform.impossible (n := n) (b := b) (g := g) (k := t) (U := U) (V := V)
  refine ⟨f.data,f.law,?_,y.nz,ng⟩
  unfold Ratio
  apply induction_two f.data
  intro i act prev prior
  have reg := regular f.data f.law i act.1 act.2
  suffices e : H U V i = t*H U V (i-1) from ⟨reg,e,f.step par nd act e⟩
  by_cases m : Active U V (i-1)
  · simpa using (prev m).2.2
  obtain ⟨q,x⟩ := f.head ng act m
  have eq : q = t := by
    by_cases l : Active U V (i-2)
    · obtain ⟨h,_,e⟩ := prior l
      rw [show i-2+1=i-1 by omega] at e
      obtain ⟨k,_,r⟩ := f.start_coeff x
      apply gap_eq par k _ nb ng
      apply mul_right_cancel₀ h
      rw [e] at r
      linear_combination r
    have zero : H U V (i-2) = 0 := by
      rw [h_def,show i-2+1=i-1 by omega,x.v,mul_zero,(no_active f.law l).2.1,sub_zero]
    have eq := (f.constants x zero).1
    apply mul_left_cancel₀ (mul_ne_zero nb ng)
    linear_combination a - eq
  rw [x.first,eq]

lemma not_both_zero [NeZero n] (hb : b = 0) (hg : g = 0) : False := by
  obtain ⟨i,x,y⟩ := f.active_pair
  have h : ∀ j, Active U V j → ¬ Active U V (j+1) := by
    apply induction_two f.data
    intro j act prev _ next
    by_cases a : Active U V (j-1)
    · exact prev a (by simpa)
    obtain ⟨u,_⟩ := f.zeros_prev act a
    have e := f.law.rightU j
    simp only [hb,hg,u,zero_mul,sub_zero] at e
    exact mul_ne_zero next.1 (regular f.data f.law j act.1 act.2) e
  exact h i x y

end Frame
end Bajnok.Wang
#print axioms Bajnok.Wang.Frame.both
