module

public import Joined.LastStretch.Avg

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- The two exact marginals of the uniform one-point incidence coupling. -/
theorem star_rank_marginals {V : Finset ℕ} {k : ℕ} (hk : k + 1 ≤ V.card)
    (F : Finset ℕ → ℝ) :
    (avg V (k+1) (fun A => ∑ x ∈ A, F (A.erase x)) =
        (k+1 : ℝ) * avg V k F) ∧
    (avg V k (fun A => ∑ x ∈ V \ A, F (insert x A)) =
        ((V.card : ℝ) - k) * avg V (k+1) F) := by
  have hV : (k : ℝ) < V.card := by exact_mod_cast (show k < V.card by omega)
  have h₁ := avg_pair hk (fun B _ => F B)
  have hs₁ :
      avg V k (fun B => ∑ x ∈ V \ B, F B) = ((V.card : ℝ) - k) * avg V k F := by
    rw [← avg_mul_left]
    apply avg_congr
    intro B hB hBk
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hB, hBk,
      Nat.cast_sub (by omega : k ≤ V.card)]
  rw [hs₁] at h₁
  have h₂ := avg_pair hk (fun B x => F (insert x B))
  have hs₂ :
      avg V (k+1) (fun B => ∑ x ∈ B, F (insert x (B.erase x))) =
        (k + 1 : ℝ) * avg V (k+1) F := by
    rw [← avg_mul_left]
    apply avg_congr
    intro B _ hBk
    rw [sum_congr rfl (fun x hx => congrArg F (insert_erase hx)), sum_const,
      nsmul_eq_mul, hBk, Nat.cast_add, Nat.cast_one]
  rw [hs₂] at h₂
  constructor
  · apply (mul_left_inj' (sub_ne_zero.mpr (ne_of_gt hV))).mp
    linear_combination h₁
  · have hp : (k : ℝ) + 1 ≠ 0 := by positivity
    apply (mul_left_inj' hp).mp
    linear_combination -h₂

/-- Moving a point from the first part to the second gives the adjacent
rank-density inequality in the extra-row bound of (8.1). -/
theorem star_rank_transfer {I O : Finset ℕ} {k l : ℕ}
    (hk : k+1 ≤ I.card) (hl : l+1 ≤ O.card)
    (F : Finset ℕ → Finset ℕ → ℝ)
    (hshift : ∀ A ⊆ I, A.card = k+1 → ∀ B ⊆ O, B.card = l →
      ∀ x ∈ A, ∀ y ∈ O \ B, F A B ≤ F (A.erase x) (insert y B)) :
    avg I (k+1) (fun A => avg O l (F A)) ≤
      avg I k (fun A => avg O (l+1) (F A)) := by
  have hO : (l : ℝ) < O.card := by exact_mod_cast (show l < O.card by omega)
  have hrow (A : Finset ℕ) (hA : A ⊆ I) (hAk : A.card = k+1) (x : ℕ) (hx : x ∈ A) :
      avg O l (F A) ≤ avg O (l+1) (F (A.erase x)) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hO)
    rw [← (star_rank_marginals hl (F (A.erase x))).2, ← avg_mul_left]
    apply avg_mono
    intro B hB hBl
    have hsum := sum_le_sum (s := O \ B) (f := fun _ => F A B)
      (g := fun y => F (A.erase x) (insert y B)) fun y hy => hshift A hA hAk B hB hBl x hx y hy
    rwa [sum_const, nsmul_eq_mul, card_sdiff_of_subset hB, hBl,
      Nat.cast_sub (by omega : l ≤ O.card)] at hsum
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k + 1 by positivity)
  rw [← (star_rank_marginals hk (fun A => avg O (l+1) (F A))).1, ← avg_mul_left]
  apply avg_mono
  intro A hA hAk
  have hsum := sum_le_sum (s := A) (f := fun _ => avg O l (F A))
    (g := fun x => avg O (l+1) (F (A.erase x))) fun x hx => hrow A hA hAk x hx
  rwa [sum_const, nsmul_eq_mul, hAk, Nat.cast_add, Nat.cast_one] at hsum

end Window.Recover
