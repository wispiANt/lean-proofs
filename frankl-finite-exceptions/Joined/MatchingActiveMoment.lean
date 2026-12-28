module

public import Joined.RoundingContraction

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- A fixed matching only needs one-pair and two-pair inclusion bounds
to control the second moment of its active mass. -/
theorem active_mass_second_moment {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℝ) (Active : Ω → I → Prop) (q : I → ℝ) (A B : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hB : 0 ≤ B)
    (hSingle : ∀ i, (∑ x, if Active x i then w x else 0) ≤ A)
    (hPair : ∀ i j, i ≠ j → (∑ x, if Active x i ∧ Active x j then w x else 0) ≤ B) :
    ∑ x, w x*(∑ i, if Active x i then q i else 0)^2 ≤
      A*(∑ i, (q i)^2)+B*(∑ i, q i)^2 := by
  classical
  let d (i j : I) := ∑ x, if Active x i ∧ Active x j then w x else 0
  have he (x : Ω) : w x*(∑ i, if Active x i then q i else 0)^2 =
      ∑ i, ∑ j, q i*q j*(if Active x i ∧ Active x j then w x else 0) := by
    simp only [sq,mul_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hi : Active x i <;> by_cases hj : Active x j <;> simp [hi,hj] <;> ring
  have hs : ∑ x, ∑ i, ∑ j, q i*q j*(if Active x i ∧ Active x j then w x else 0) =
      ∑ i, ∑ j, q i*q j*d i j := by
    rw [sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset I))]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [d,mul_sum]
  rw [sum_congr rfl (fun x _ => he x),hs]
  have H (i j : I) : d i j ≤ (if i = j then A else 0)+B := by
    by_cases hij : i = j
    · subst j
      simpa [d,hB] using (hSingle i).trans (le_add_of_nonneg_right hB)
    · simpa [d,hij] using hPair i j hij
  have hTerm (i j : I) : q i*q j*d i j ≤ q i*q j*((if i = j then A else 0)+B) :=
    mul_le_mul_of_nonneg_left (H i j) (mul_nonneg (hq i) (hq j))
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hTerm i j))).trans_eq ?_
  simp_rw [mul_add,sum_add_distrib]
  congr 1
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · simp [sq]
      ring
    · intro j _ h
      simp [h.symm]
    · simp
  · simp only [sq,mul_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

end WindowRanks
