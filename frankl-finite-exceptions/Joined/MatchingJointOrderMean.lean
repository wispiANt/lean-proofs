module

public import Joined.MatchingOrderMeanPhase

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The uniform two-part order experiment has the product of the
two central slice phase means. The dimensions of the two orders
may differ. -/
theorem matching_joint_order_mean {n m k l : ℕ} (c : Fin n → ℝ) (d : Fin m → ℝ)
    (S : ℝ) (hk : k ≤ n) (hl : l ≤ m) :
    let P := Equiv.Perm (Fin n)
    let Q := Equiv.Perm (Fin m)
    let X (o : P) : SlicePoint n k :=
      ⟨orderedPrefix o k,mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card o hk⟩⟩
    let Y (q : Q) : SlicePoint m l :=
      ⟨orderedPrefix q l,mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card q hl⟩⟩
    ((∑ o : P × Q, ∑ π : P × Q,
      matchingLinearPhase c S π.1 (X o.1)*matchingLinearPhase d S π.2 (Y o.2))/
      (Fintype.card (P × Q) : ℂ)^2) =
    matchingMeanLinearPhase (k := k) c S*matchingMeanLinearPhase (k := l) d S := by
  classical
  intro P Q X Y
  let C (p o : P) := matchingLinearPhase c S p (X o)
  let D (q o : Q) := matchingLinearPhase d S q (Y o)
  have hA :
      (∑ o : P × Q, ∑ π : P × Q, C π.1 o.1*D π.2 o.2) =
      (∑ p : P, ∑ o : P, C p o)*(∑ q : Q, ∑ o : Q, D q o) := by
    have hTerm (o : P × Q) : (∑ π : P × Q, C π.1 o.1*D π.2 o.2) =
        (∑ p : P,C p o.1)*(∑ q : Q,D q o.2) := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum,← sum_mul]
    simp only [hTerm]
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,← sum_mul]
    rw [sum_comm (f := fun o p => C p o),sum_comm (f := fun o q => D q o)]
  rw [hA,Fintype.card_prod,Nat.cast_mul]
  rw [← matching_mean_linear_phase_orders c S hk,← matching_mean_linear_phase_orders d S hl]
  simp only [← sum_div,div_div]
  rw [mul_pow]
  ring

end WindowRanks
