module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! A family without an r-point zero sum for r at least six must avoid
one of the two fixed sizes three and four. -/

open Finset

namespace Diffuse

def HasZeroSumOfSize {E : Type*} [AddCommMonoid E] (A : Set E) (n : ℕ) : Prop :=
  ∃ a : Fin n → E, (∀ i, a i ∈ A) ∧ ∑ i, a i = 0

theorem HasZeroSumOfSize.add {E : Type*} [AddCommMonoid E] {A : Set E} {j k : ℕ}
    (h₁ : HasZeroSumOfSize A j) (h₂ : HasZeroSumOfSize A k) :
    HasZeroSumOfSize A (j+k) := by
  obtain ⟨x,hx,hsx⟩ := h₁
  obtain ⟨y,hy,hsy⟩ := h₂
  let z : Fin (j+k) → E := Fin.addCases x y
  have hz₁ (i : Fin j) : z (Fin.castAdd k i) = x i := Fin.addCases_left i
  have hz₂ (i : Fin k) : z (Fin.natAdd j i) = y i := Fin.addCases_right i
  refine ⟨z,?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => rw [hz₁]; exact hx i
    | right i => rw [hz₂]; exact hy i
  · rw [Fin.sum_univ_add]
    simp only [hz₁,hz₂,hsx,hsy,zero_add]

theorem HasZeroSumOfSize.mul {E : Type*} [AddCommMonoid E] {A : Set E} {k : ℕ}
    (h : HasZeroSumOfSize A k) (n : ℕ) : HasZeroSumOfSize A (n*k) := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact ⟨Fin.elim0,fun i => i.elim0,by simp⟩
  | succ n ih => rw [Nat.succ_mul]; exact ih.add h

theorem zero_sum_three_or_four_obstruction {E : Type*} [AddCommMonoid E] (A : Set E) (r : ℕ)
    (hr : 6 ≤ r) (h : ¬ HasZeroSumOfSize A r) :
    (¬ HasZeroSumOfSize A 3) ∨ (¬ HasZeroSumOfSize A 4) := by
  by_contra! hn
  let b := r % 3
  have hb : b < 3 := Nat.mod_lt _ (by norm_num)
  have hle : 4*b ≤ r := by
    have he : r = 3*(r/3)+b := (Nat.div_add_mod r 3).symm
    omega
  let a := (r-4*b)/3
  have he : a*3 + b*4 = r := by
    dsimp [a,b] at *
    omega
  apply h
  rw [← he]
  exact (hn.1.mul a).add (hn.2.mul b)

end Diffuse
