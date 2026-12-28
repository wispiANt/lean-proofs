module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic
public import Joined.Window.Defs

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The field at a row after deletion is the uniform mean over
all reextensions, including restoration of the deleted label. -/
noncomputable def deletionReextension {n : ℕ} (g : Row n → ℝ) (X : Row n) (x : Fin n) : ℝ :=
  𝔼 y ∈ (X.erase x)ᶜ, g (insert y (X.erase x))

private theorem deletion_reextension_sum {n : ℕ} (g : Row n → ℝ) (X : Row n)
    (x : Fin n) (hx : x ∈ X) (F : ℝ → ℝ) (hF : F 0 = 0) :
    (𝔼 y ∈ (X.erase x)ᶜ, F (g (insert y (X.erase x))-g X)) =
      (∑ y ∈ Xᶜ, F (g (rightShift X x y)-g X))/((Xᶜ.card : ℝ)+1) := by
  rw [compl_erase,expect_eq_sum_div_card,sum_insert (by simpa using hx),
    insert_erase hx,sub_self,hF,zero_add,card_insert_of_notMem (by simpa using hx),Nat.cast_add,Nat.cast_one]
  rfl

/-- The conditional drift of a uniform deletion is the normalized
sum of exchange increments from a selected to an unused label. -/
theorem field_deletion_drift {n : ℕ} (g : Row n → ℝ) (X : Row n) :
    (𝔼 x ∈ X, ((𝔼 y ∈ (X.erase x)ᶜ, g (insert y (X.erase x)))-g X)) =
      (∑ x ∈ X, ∑ y ∈ Xᶜ, (g (rightShift X x y)-g X)) /
        ((X.card : ℝ)*((Xᶜ.card : ℝ)+1)) := by
  have h x (hx : x ∈ X) :
      (𝔼 y ∈ (X.erase x)ᶜ, g (insert y (X.erase x)))-g X =
        (∑ y ∈ Xᶜ, (g (rightShift X x y)-g X))/((Xᶜ.card : ℝ)+1) := by
    have hn : ((X.erase x)ᶜ).Nonempty := by rw [compl_erase]; exact insert_nonempty _ _
    nth_rewrite 1 [← expect_const hn (g X)]
    rw [← expect_sub_distrib]
    exact deletion_reextension_sum g X x hx id rfl
  rw [expect_congr rfl h,expect_eq_sum_div_card,← sum_div,div_div,mul_comm]

/-- The deletion second moment is bounded by the normalized
exchange square sum. The numerator omits restorations, whose
increment is zero. -/
theorem field_deletion_second_moment {n : ℕ} (g : Row n → ℝ) (X : Row n) :
    (𝔼 x ∈ X, ((𝔼 y ∈ (X.erase x)ᶜ, g (insert y (X.erase x)))-g X)^2) ≤
      (∑ x ∈ X, ∑ y ∈ Xᶜ, (g (rightShift X x y)-g X)^2) /
        ((X.card : ℝ)*((Xᶜ.card : ℝ)+1)) := by
  have h x (hx : x ∈ X) :
      ((𝔼 y ∈ (X.erase x)ᶜ, g (insert y (X.erase x)))-g X)^2 ≤
        (∑ y ∈ Xᶜ, (g (rightShift X x y)-g X)^2)/((Xᶜ.card : ℝ)+1) := by
    let S := (X.erase x)ᶜ
    let F y := g (insert y (X.erase x))-g X
    have hn : S.Nonempty := by dsimp only [S]; rw [compl_erase]; exact insert_nonempty _ _
    have hJ := expect_mul_sq_le_sq_mul_sq S F (fun _ => 1)
    simp only [mul_one,one_pow,expect_const hn] at hJ
    nth_rewrite 1 [← expect_const hn (g X)]
    rw [← expect_sub_distrib]
    refine hJ.trans_eq ?_
    exact deletion_reextension_sum g X x hx (fun z => z^2) (by norm_num)
  refine (expect_le_expect h).trans_eq ?_
  rw [expect_eq_sum_div_card,← sum_div,div_div,mul_comm]

end WindowRanks
