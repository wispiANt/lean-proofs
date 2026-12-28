module

public import Joined.ContainingShrinkExchange
public import Joined.HiddenTerminalExchange

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The containing shrink defect is the observed field's deletion
drift, with the exact conversion between the two exchange rates. -/
theorem containing_shrink_defect_drift {n k : ℕ} (X : Row n) (hX : X.card ≤ k)
    (hk : k < n) (F : Row n → ℝ) :
    (𝔼 B ∈ (slice n (k+1)).filter (X ⊆ ·), 𝔼 x ∈ B, F (B.erase x)) -
      (𝔼 A ∈ (slice n k).filter (X ⊆ ·), F A) =
    ((X.card : ℝ)*((Xᶜ.card : ℝ)+1))/(((k : ℝ)+1)*(n-k : ℕ))*
      hiddenPartDeletionDrift .contains k F X := by
  classical
  let H (X : Row n) := 𝔼 A ∈ hiddenPartRows .contains k X, F A
  let S := (slice n k).filter (X ⊆ ·)
  have hS : hiddenPartRows .contains k X = S := by
    ext A
    simp only [S,hiddenPartRows,mem_filter]
  let d := (((k : ℝ)+1)*(n-k : ℕ))
  have hd : 0 < d := by
    have hp : 0 < ((n-k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-k by omega)
    exact mul_pos (by positivity) hp
  have hStep (A : Row n) (hA : A ∈ S) :
      (F A+∑ x ∈ A, 𝔼 y ∈ Aᶜ, F (rightShift A x y))/((k : ℝ)+1)-F A =
        hiddenExchangeSum F A/(2*d) := by
    have ha := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    have hPop : Aᶜ.card = n-k := by rw [card_compl,Fintype.card_fin,ha]
    have hs := field_swap_increment_sum F A id rfl
    simp only [id_eq] at hs
    change hiddenExchangeSum F A = _ at hs
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,ha,hPop] at hs
    rw [hs]
    simp only [expect_eq_sum_div_card,hPop,← sum_div]
    dsimp only [d]
    have hPos : 0 < ((n-k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-k by omega)
    field_simp <;> ring
  have hComm : (𝔼 A ∈ S, hiddenExchangeSum F A) = hiddenExchangeSum H X := by
    unfold hiddenExchangeSum
    rw [expect_sum_comm]
    apply sum_congr rfl
    intro p _
    rw [expect_sub_distrib]
    unfold H
    rw [hS,hidden_part_relabel_mean,hS]
  rw [containing_shrink_exchange X hX hk F,← expect_sub_distrib]
  change (𝔼 A ∈ S,
    ((F A+∑ x ∈ A, 𝔼 y ∈ Aᶜ, F (rightShift A x y))/((k : ℝ)+1)-F A)) =
    ((X.card : ℝ)*((Xᶜ.card : ℝ)+1))/d*hiddenPartDeletionDrift .contains k F X
  rw [expect_congr rfl hStep,← expect_div,hComm]
  by_cases hE : X.card = 0
  · have hz : X = ∅ := card_eq_zero.mp hE
    have hZ : hiddenExchangeSum H X = 0 := by simp [hz,hiddenExchangeSum]
    simp [hE,hZ]
  · have Hp : 0 < (X.card : ℝ)*((Xᶜ.card : ℝ)+1) :=
      mul_pos (by exact_mod_cast (Nat.pos_of_ne_zero hE)) (by positivity)
    have HE := field_deletion_laplacian H X
    rw [← sum_neg_distrib] at HE
    simp only [neg_sub] at HE
    change hiddenPartDeletionDrift .contains k F X =
      hiddenExchangeSum H X/(2*(X.card : ℝ)*((Xᶜ.card : ℝ)+1)) at HE
    rw [HE]
    have hP₀ : (X.card : ℝ) ≠ 0 := by exact_mod_cast hE
    field_simp <;> ring

end WindowRanks
