module

public import Four.Variance
public import Four.Insertion

@[expose] public section
open Matrix Finset Zhang Recht
open scoped MatrixOrder ComplexOrder
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n] {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
local notation "M" => Mat d ℂ

lemma direction_zero (hn : 4 ≤ n) (b : Fin n) : ∑ i, direction b i = 0 := by
  have g : (4:ℝ) ≤ n := by exact_mod_cast hn
  let s := univ.erase (0 : Fin n)
  have t : (s.card : ℝ) = (n-1:ℝ) := count_nonzero hn
  rw [← sum_erase_add _ _ (mem_univ 0),show direction b 0 = 1 by simp [direction,interior]]
  by_cases hb : b = 0
  · subst b
    have e (i) (hi : i ∈ s) : direction 0 i = -1/(n-1:ℝ) := by
      simp [direction,interior,(mem_erase.mp hi).1]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,t]
    have u : (n-1:ℝ) ≠ 0 := by linarith
    field_simp; ring
  have m : b ∈ s := mem_erase.mpr ⟨hb,mem_univ _⟩
  have e (i) (hi : i ∈ s.erase b) : direction b i = -2/(n-2:ℝ) := by
    simp [direction,interior,(mem_erase.mp hi).1,(mem_erase.mp (mem_erase.mp hi).2).1,hb]
  rw [← sum_erase_add _ _ m,sum_congr rfl e,sum_const,nsmul_eq_mul,
    card_erase_of_mem m,Nat.cast_sub (card_pos.mpr ⟨b,m⟩),t,Nat.cast_one,
    show direction b b = 1 by simp [direction,interior]]
  have u : (n-2:ℝ) ≠ 0 := by linarith
  field_simp; ring

lemma sum_right (hn : 4 ≤ n) (a b : Fin n) : ∑ c, coefficient a b c = 0 := by
  have e (c : Fin n) : remainder a b c = (n:ℝ)/denom n * kernel b a c := by
    simp only [kernel,of_apply,size_inside,remainder]; split <;> simp
  simp only [coefficient,e,sum_add_distrib,← mul_sum,kernel_sum hn,direction_zero hn,
    mul_zero,add_zero]

theorem cubic_compl (hn : 4 ≤ n) (X : Fin n → M) :
    cubicForm (fun i => 1-X i) = -cubicForm X := by
  have r (Y Z : Fin n → M) :
      trilinear Y Z (fun i => 1-X i) = -trilinear Y Z X := by
    simp only [trilinear,Matrix.mul_sub,Matrix.mul_one,smul_sub,sum_sub_distrib,
      ← Finset.sum_smul,sum_right hn,zero_smul,sum_neg_distrib,zero_sub]
  have l (Y Z : Fin n → M) :
      trilinear (fun i => 1-X i) Y Z = -trilinear X Y Z := by
    have s (b c : Fin n) : ∑ a, coefficient a b c = 0 :=
      (sum_congr rfl (fun a _ => coeff_symm a b c)).trans (sum_right hn c b)
    simp only [trilinear,Matrix.sub_mul,Matrix.one_mul,smul_sub,sum_sub_distrib]
    conv_lhs =>
      lhs; arg 2; ext b; rw [sum_comm]
    simp only [← Finset.sum_smul,s,zero_smul,sum_const_zero,zero_sub]
  change trilinear (fun i => 1-X i) (fun i => 1-X i) (fun i => 1-X i) = -trilinear X X X
  rw [l,r,middle_compl hn,neg_neg]

end
end UI4
