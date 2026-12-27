module

public import Four.Coefficients
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset Recht
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n]
set_option maxHeartbeats 2000000

def denom (n : ℕ) : ℝ := (n-1 : ℝ)*(n-2 : ℝ)*(n-3 : ℝ)
def interior (b a : Fin n) := a ≠ 0 ∧ a ≠ b
instance (b a : Fin n) : Decidable (interior b a) := by unfold interior; infer_instance

/-- The rank-one vector is d₀ at b=0, and w_b otherwise. -/
def direction (b a : Fin n) : ℝ :=
  if interior b a then if b = 0 then -1 / (n-1 : ℝ) else -2 / (n-2 : ℝ) else 1

def signWeight (b : Fin n) : ℝ := if b = 0 then 1 else -1 / (n-1 : ℝ)

def pairs (a b c : Fin n) : ℝ := (if a = c then 1 else 0) + (if a+c = b then 1 else 0)

def remainder (a b c : Fin n) : ℝ :=
  if interior b a ∧ interior b c then
    (n : ℝ) / denom n * (pairs a b c - 2 / (if b = 0 then (n-1 : ℝ) else (n-2 : ℝ)))
  else 0

def numerator (a b c : Fin n) : ℝ :=
  if interior b a ∧ interior b c then
    (n : ℝ) * (pairs a b c + if b = 0 then 1 else 0) - 6
  else if interior b a ∨ interior b c then
    if b = 0 then -((n-2 : ℝ)*(n-3 : ℝ)) else 2*(n-3 : ℝ)
  else if b = 0 then denom n else -((n-2 : ℝ)*(n-3 : ℝ))

lemma polynomial_eq (a b c : Fin n) :
    Cyclic.polynomial a (b-a) (c-b) = (numerator a b c : ℂ) := by
  have e : b-a+(c-b) = c-a := by abel
  have f : a+(c-b) = a+c-b := by abel
  simp only [Cyclic.polynomial,Cyclic.moment,add_sub_cancel,e,f,sub_eq_zero,
    numerator,pairs,interior,denom]
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · subst a
      by_cases hc : c = 0 <;> simp [hc] <;> ring
    by_cases hc : c = 0
    · subst c; simp [ha,Ne.symm ha]; ring
    simp [ha,hc,Ne.symm ha]
    split_ifs <;> first | (push_cast; ring1) | grind
  by_cases ha : a = 0
  · subst a
    by_cases hc : c = 0
    · subst c; simp [hb,Ne.symm hb]; ring
    by_cases h : c = b <;> simp [hb,hc,h,Ne.symm hb] <;> ring
  by_cases h : a = b
  · subst a
    by_cases hc : c = 0
    · subst c; simp [hb,Ne.symm hb]; ring
    by_cases g : c = b <;> simp [hb,hc,g,eq_comm] <;> ring
  by_cases hc : c = 0
  · subst c; simp [ha,hb,h,Ne.symm ha,Ne.symm hb,Ne.symm h]; ring
  by_cases g : c = b
  · subst c; simp [ha,hb,h,Ne.symm h]; ring
  simp [ha,hb,h,hc,g,Ne.symm h]
  split_ifs <;> first | (push_cast; ring1) | grind

lemma factor (hn : 4 ≤ n) (a b c : Fin n) :
    numerator a b c / denom n =
      signWeight b * direction b a * direction b c + remainder a b c := by
  have g : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n-1 : ℝ) ≠ 0 := by linarith
  have h₂ : (n-2 : ℝ) ≠ 0 := by linarith
  have h₃ : (n-3 : ℝ) ≠ 0 := by linarith
  by_cases ha : interior b a <;> by_cases hc : interior b c <;> by_cases hb : b = 0 <;>
    simp only [numerator,denom,direction,signWeight,remainder,ha,hc,
      and_self,and_false,false_and,or_self,true_or,or_true,ite_true,ite_false] <;>
    simp only [hb,ite_true,ite_false] <;>
    field_simp <;> ring

theorem Cyclic.factorization (p : Cyclic n) (hn : 4 ≤ n) (a b c : Fin n) :
    p.weight (a,b,c) =
      ((signWeight b * direction b a * direction b c + remainder a b c : ℝ) : ℂ) := by
  rw [p.weight_eq,polynomial_eq,← factor hn,Complex.real_smul]
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold rate denom
  push_cast
  rw [inv_div]
  simp only [inv_pow,div_eq_mul_inv]
  field_simp

end
end UI4
