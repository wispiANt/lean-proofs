module

public import Shen.Structure.Balance.Turn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

@[expose] public section
namespace BrualdiShen.Restore
open Finset
variable {m n : ℕ} {A B : Board m n} {p : Pairs m}

/-- Agreement is counted at both endpoints. -/
theorem col_agreement (ha : Balanced A) (hs : ∀ i x, IsSign (B i x))
    (hp : Consistent B p) (x : Fin n) :
    (∑ i, if B i x = B (p.mate i) x then (1:ℕ) else 0) ≤
      2 * ∑ i, if A i x ≠ B i x then (1:ℕ) else 0 := by
  by_cases ex : ∃ j, B j x = B (p.mate j) x
  · obtain ⟨j,hj⟩ := ex
    let z := B j x
    have hz : IsSign z := hs j x
    have eq (i) :
        2 * (if B i x = B (p.mate i) x then (1:ℤ) else 0) =
          z * B i x + z * B (p.mate i) x := by
      split
      · rename_i h
        have e : B i x = z := hp x i j h hj
        rw [← h,e,Staircase.sqSign hz]
        decide
      · rename_i h
        have he : B (p.mate i) x = -B i x := by
          rcases hs i x with u|u <;> rcases hs (p.mate i) x with v|v <;> omega
        rw [he,mul_neg]; omega
    have sum := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
    have swap : ∑ i, z * B (p.mate i) x = ∑ i, z * B i x :=
      Equiv.sum_comp (p.inv.toPerm p.mate) (fun i => z * B i x)
    rw [← mul_sum,sum_add_distrib,swap] at sum
    have bound (i) : z * B i x - z * A i x ≤
        2 * (if A i x ≠ B i x then (1:ℤ) else 0) := by
      rcases hz with e|e <;> rcases hs i x with u|u <;>
        rcases ha.signs i x with v|v <;> norm_num [e,u,v]
    have hle := sum_le_sum (s := univ) (fun i _ => bound i)
    rw [sum_sub_distrib,← mul_sum,← mul_sum,ha.cols,mul_zero,sub_zero,← mul_sum] at hle
    rw [← mul_sum] at sum
    have h : (∑ i, if B i x = B (p.mate i) x then (1:ℤ) else 0) ≤
        2 * ∑ i, if A i x ≠ B i x then (1:ℤ) else 0 := by omega
    exact_mod_cast h
  · push Not at ex
    simp [ex]

theorem edits_sum (A B : Board m n) :
    edits A B = ∑ i, ∑ x, if A i x ≠ B i x then 1 else 0 := by
  simp only [edits,card_filter,Fintype.sum_prod_type]

theorem agreement (ha : Balanced A) (hs : ∀ i x, IsSign (B i x))
    (hp : Consistent B p) :
    (∑ i, ∑ x, if B i x = B (p.mate i) x then 1 else 0) ≤ 2 * edits A B := by
  rw [edits_sum,sum_comm]
  conv => rhs; rw [sum_comm,mul_sum]
  exact sum_le_sum fun x _ => col_agreement ha hs hp x

end BrualdiShen.Restore
