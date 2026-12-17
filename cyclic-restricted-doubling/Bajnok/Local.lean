module

public import Bajnok.Reduction
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Bajnok.Wang
open Finset
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K} {b g : K}

lemma h_def (U V : ℤ → K) (i : ℤ) :
    H U V i = U (i-1) * V (i+1) - U i * V i := by
  simp [H,F,show i-1+2 = i+1 by omega]

structure Law (U V : ℤ → K) (b g : K) : Prop where
  cross : ∀ i, U i * V (i+1) = U (i+1) * V i
  three : ∀ i, U (i-1)*V (i+2) - U i * V (i+1) = b * H U V i + g * H U V (i+1)

lemma law (d : BlockData n U V) : ∃ b g, Law U V b g := by
  obtain ⟨w,h⟩ := d.shifts 2
  refine ⟨w 0,w 1,?_,?_⟩
  · intro i
    simpa [F,sub_eq_zero] using d.cross i
  · intro i
    have e := h (i-1)
    norm_num [F,sum_range_succ] at e
    simpa only [show i-1+3 = i+2 by omega,show i+2-1 = i+1 by omega,sub_add_cancel] using e

namespace Law
variable (l : Law U V b g)
include l

lemma prev (i : ℤ) : U (i-1) * V i = U i * V (i-1) := by
  simpa using l.cross (i-1)

lemma rightU (i : ℤ) : (U (i+1)-b*U i)*H U V i = (g*U i-U (i-1))*H U V (i+1) := by
  have t := l.three i
  simp only [h_def,add_sub_cancel_right,show i+1+1 = i+2 by omega] at t ⊢
  linear_combination U i * t + U i * l.cross i

lemma leftV (i : ℤ) : (V (i+1)-b*V i)*H U V (i-1) = (g*V i-V (i-1))*H U V i := by
  have t := l.three (i-1)
  rw [show i-1+2 = i+1 by omega,sub_add_cancel] at t
  simp only [h_def,sub_add_cancel] at t ⊢
  linear_combination V i * t + V i * l.prev i

lemma leftU (i : ℤ) (v : V i ≠ 0) :
    (U (i+1)-b*U i)*H U V (i-1) = (g*U i-U (i-1))*H U V i := by
  apply mul_right_cancel₀ v
  linear_combination U i * l.leftV i - H U V (i-1) * l.cross i + H U V i * l.prev i

lemma rightV (i : ℤ) (u : U i ≠ 0) :
    (V (i+1)-b*V i)*H U V i = (g*V i-V (i-1))*H U V (i+1) := by
  apply mul_right_cancel₀ u
  linear_combination V i * l.rightU i + H U V i * l.cross i - H U V (i+1) * l.prev i

lemma active_zero {i : ℤ} (u : U i ≠ 0) (v : V i ≠ 0) (h : H U V i = 0) :
    U (i-1) ≠ 0 ∧ V (i-1) ≠ 0 ∧ U (i+1) ≠ 0 ∧ V (i+1) ≠ 0 := by
  have eq := sub_eq_zero.mp ((h_def U V i).symm.trans h)
  obtain ⟨a,d⟩ := mul_ne_zero_iff.mp (eq.trans_ne (mul_ne_zero u v))
  exact ⟨a,(mul_ne_zero_iff.mp ((l.prev i).symm.trans_ne (mul_ne_zero a v))).2,
    (mul_ne_zero_iff.mp ((l.cross i).symm.trans_ne (mul_ne_zero u d))).1,d⟩

lemma propagate {i : ℤ} (u : U i ≠ 0) (v : V i ≠ 0) (h : H U V i = 0)
    (e : U i = b * U (i-1)) (ng : b*g ≠ 1) :
    U (i+1) = b*U i ∧ H U V (i+1) = 0 := by
  obtain ⟨a,_,_,_⟩ := l.active_zero u v h
  have eq : U (i+1) = b*U i := by
    apply mul_right_cancel₀ v
    apply mul_left_cancel₀ a
    have hh := (h_def U V i).symm.trans h
    linear_combination -U (i-1) * l.cross i + U i * hh + U i * V i * e
  refine ⟨eq,?_⟩
  have r := l.rightU i
  rw [h,mul_zero,eq_comm] at r
  refine (mul_eq_zero.mp r).resolve_left ?_
  intro z
  apply ng
  apply mul_right_cancel₀ a
  linear_combination z - g * e


lemma entry {i : ℤ} (u : U i ≠ 0) (v : V i ≠ 0) (h : H U V i = 0)
    (hp : H U V (i-1) ≠ 0) : U i = b * U (i-1) ∧ b*g ≠ 1 := by
  obtain ⟨a,c,_,_⟩ := l.active_zero u v h
  have t := l.rightU (i-1)
  rw [sub_add_cancel,h,mul_zero] at t
  have e := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right hp)
  have r := l.leftU (i-1) c
  rw [sub_add_cancel,e,sub_self,zero_mul,eq_comm] at r
  have f := sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_right hp)
  refine ⟨e,fun ng => hp ?_⟩
  rw [h_def,sub_add_cancel,← f,mul_assoc,l.prev i,e]
  linear_combination U (i-1) * V (i-1) * ng

end Law

lemma both_sides [NeZero n] (d : BlockData n U V) (i : ℤ) :
    (∃ j ≤ i, U j = 0) ∧ (∃ j ≥ i, U j = 0) := by
  have z (j : ℤ) : U (j*n) = 0 := by simpa [d.gap.1] using d.uper.int_mul j 0
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast NeZero.pos n
  constructor
  · exact ⟨min i 0*n,by nlinarith [min_le_left i 0,min_le_right i 0],z _⟩
  · exact ⟨max i 0*n,by nlinarith [le_max_left i 0,le_max_right i 0],z _⟩

lemma forward {p : ℤ} {P : ∀ j : ℤ, p ≤ j → Prop} (base : P p le_rfl)
    (succ : ∀ j hj, P j hj → P (j+1) (by omega)) (j : ℤ) (hj : p ≤ j) : P j hj := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, j = p + m := ⟨(j-p).toNat,by omega⟩
  subst j
  induction m with
  | zero => simpa using base
  | succ m ih =>
    simpa only [Nat.cast_succ,← add_assoc] using succ (p+m) (by omega) (ih (by omega))

lemma regular [NeZero n] (d : BlockData n U V) (l : Law U V b g)
    (i : ℤ) (u : U i ≠ 0) (v : V i ≠ 0) : H U V i ≠ 0 := by
  intro hz
  obtain ⟨⟨p,lp,zp⟩,⟨q,lq,zq⟩⟩ := both_sides d i
  have step (j : ℤ) (hj : p ≤ j) (a : U j ≠ 0) (c : V j ≠ 0) (h : H U V j = 0) :
      U j = b*U (j-1) ∧ b*g ≠ 1 := by
    induction j, hj using forward with
    | base => exact (a zp).elim
    | succ j _ ih =>
      by_cases e : H U V j = 0
      · obtain ⟨x,y,_,_⟩ := l.active_zero a c h
        rw [add_sub_cancel_right] at x y ⊢
        obtain ⟨r,s⟩ := ih x y e
        exact ⟨(l.propagate x y e r s).1,s⟩
      exact l.entry a c h (by simpa)
  have go (j : ℤ) (hj : i ≤ j) : U j ≠ 0 ∧ V j ≠ 0 ∧ H U V j = 0 := by
    induction j, hj using forward with
    | base => exact ⟨u,v,hz⟩
    | succ j le ih =>
      obtain ⟨x,y,h⟩ := ih
      obtain ⟨_,_,x',y'⟩ := l.active_zero x y h
      obtain ⟨r,s⟩ := step j (lp.trans le) x y h
      exact ⟨x',y',(l.propagate x y h r s).2⟩
  exact (go q lq).1 zq

end Bajnok.Wang
#print axioms Bajnok.Wang.regular
