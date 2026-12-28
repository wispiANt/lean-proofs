module

public import Joined.Tree.PoolLikelihood
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

variable {α : Type*} [DecidableEq α]

theorem cellOccupancy_card {A T : Finset α} (hT : T ⊆ A) (j i : ℕ) :
    ((A.powersetCard (j + i)).filter (fun S => (S ∩ T).card = i)).card =
      (A.card - T.card).choose j * T.card.choose i := by
  have he := cellWeight (A \ T) T (fun _ => 1) j i
    (disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2)
  rw [sdiff_union_of_subset hT] at he
  have h : (((A.powersetCard (j + i)).filter (fun S => (S ∩ T).card = i)).card : ℝ) =
      ((A.card - T.card).choose j : ℝ) * T.card.choose i := by
    simpa [es, card_powersetCard, card_sdiff_of_subset hT, nsmul_eq_mul] using he
  exact_mod_cast h

/-- Choose the marked set with its product weights and fill the unmarked
slots uniformly, with a fixed number of marked places in the pool.
The marginal on pools is the normalized two-cell weight of §25.3(b). -/
theorem weighted_pool_marginal (A : Finset α) (w : α → ℝ) (f : Finset α → ℝ)
    (k j i : ℕ) (hk : k ≤ A.card) (hj : j ≤ A.card - k) (hi : i ≤ k)
    (hw : ∀ x ∈ A, 0 < w x) :
    wmean A w (j + i) (fun S => 𝔼 T ∈ (A.powersetCard k).filter
      (fun T => (S ∩ T).card = i), f T) =
    (𝔼 T ∈ A.powersetCard k, Real.exp (logCellLikelihood A w j i T) * f T) /
      (𝔼 T ∈ A.powersetCard k, Real.exp (logCellLikelihood A w j i T)) := by
  let S := A.powersetCard (j + i)
  let T := A.powersetCard k
  let R (X Y : Finset α) := (X ∩ Y).card = i
  let e (X : Finset α) := ∏ x ∈ X, w x
  let W := fun Y => Real.exp (logCellLikelihood A w j i Y)
  let C := (A.card - k).choose j * k.choose i
  have hC : (C : ℝ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (Nat.choose_pos hj).ne' (Nat.choose_pos hi).ne')
  have hS : S.Nonempty := powersetCard_nonempty.mpr (by omega)
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have hrow (X : Finset α) (hX : X ∈ S) :
      (T.filter (R X)).card = (A.card - (j + i)).choose (k - i) * (j + i).choose i := by
    have h := cellOccupancy_card (mem_powersetCard.mp hX).1 (k - i) i
    rw [Nat.sub_add_cancel hi, (mem_powersetCard.mp hX).2] at h
    simpa [T, R, inter_comm X] using h
  have hcol (Y : Finset α) (hY : Y ∈ T) : (S.filter fun X => R X Y).card = C := by
    have h := cellOccupancy_card (mem_powersetCard.mp hY).1 j i
    rwa [(mem_powersetCard.mp hY).2] at h
  have hwY (Y : Finset α) (hY : Y ∈ T) :
      (∑ X ∈ S.filter fun X => R X Y, e X) = W Y := by
    obtain ⟨hy, hcardY⟩ := mem_powersetCard.mp hY
    exact (exp_logCellLikelihood_eq A Y w j i hy
      (by rwa [card_sdiff_of_subset hy, hcardY]) (by rwa [hcardY]) hw).symm
  have havg (g : Finset α → ℝ) :
      (𝔼 X ∈ S, e X * 𝔼 Y ∈ T.filter (R X), g Y) =
        (𝔼 Y ∈ T, W Y * g Y) / C := by
    simp_rw [mul_expect]
    rw [expect_regular_incidence S T R hrow hcol]
    have hinner (Y : Finset α) (hY : Y ∈ T) :
        (𝔼 X ∈ S.filter (fun X => R X Y), e X * g Y) = W Y * g Y / C := by
      rw [expect_eq_sum_div_card, hcol Y hY, ← sum_mul, hwY Y hY]
    rw [expect_congr rfl hinner, expect_eq_sum_div_card, expect_eq_sum_div_card, ← sum_div, div_right_comm]
  have hmean : (𝔼 X ∈ S, e X) = (𝔼 Y ∈ T, W Y) / C := by
    have h := havg (fun _ => 1)
    have hne (X : Finset α) (hX : X ∈ S) : (T.filter (R X)).Nonempty := by
      apply card_pos.mp
      rw [hrow X hX]
      exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    simp only [mul_one] at h
    rw [expect_congr rfl (fun X hX => by rw [expect_const (hne X hX), mul_one])] at h
    exact h
  calc
    _ = (𝔼 X ∈ S, e X * 𝔼 Y ∈ T.filter (R X), f Y) / (𝔼 X ∈ S, e X) := by
      simp only [wmean, es, S, T, R, e, expect_eq_sum_div_card]
      rw [div_div_div_cancel_right₀ hcard]
    _ = _ := by
      rw [havg f, hmean, div_div_div_cancel_right₀ hC]

end WindowTree
