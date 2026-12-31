module
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform averages on finite products. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset
noncomputable section
variable {A B I : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

def avg (f : A → ℝ) := (∑ a, f a) / Fintype.card A

theorem avg_const (c : ℝ) : avg (fun _ : A => c) = c := by
  have hp : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avg,sum_const,nsmul_eq_mul,card_univ,mul_comm,mul_div_cancel_right₀ _ hp]

omit [Nonempty A] in
theorem avg_add (f g : A → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by rw [avg,avg,avg,sum_add_distrib,add_div]

omit [Nonempty A] in
theorem avg_sub (f g : A → ℝ) :
    avg (fun a => f a - g a) = avg f - avg g := by rw [avg,avg,avg,sum_sub_distrib,sub_div]

omit [Nonempty A] in
theorem avg_mul (c : ℝ) (f : A → ℝ) :
    avg (fun a => c * f a) = c * avg f := by rw [avg,avg,← mul_sum,mul_div_assoc]

omit [Nonempty A] in
theorem avg_sum (s : Finset I) (f : I → A → ℝ) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  simp only [avg]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

omit [Nonempty A] in
theorem avg_le {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

theorem avg_pick (f : A → ℝ) {b : ℝ} (h : avg f < b) : ∃ a, f a < b := by
  by_contra! hn
  exact h.not_ge ((avg_const (A := A) b).symm.le.trans (avg_le hn))

variable [DecidableEq I] [Fintype I]

def step (i : I) (f : (I → A) → ℝ) (x : I → A) :=
  avg (fun a => f (Function.update x i a))

def swapLabel (i : I) : Equiv.Perm ((I → A) × A) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv p := by simp
  right_inv p := by simp

theorem avg_step (i : I) (f : (I → A) → ℝ) : avg (step i f) = avg f := by
  have h := Equiv.sum_comp (swapLabel (A := A) i) (fun p => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have eq : avg (step i f) = avg (fun x => avg (fun _ : A => f x)) := by
    simp only [step,avg,div_eq_mul_inv,← sum_mul]
    rw [show (∑ x : I → A, ∑ a : A, f (Function.update x i a)) = _ from h]
  simpa only [avg_const] using eq

end
end AsymmetricCovering.Liu
