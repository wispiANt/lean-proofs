module

public import FixedProof.ModifiedMoments
public import FixedProof.Scores.Greedy

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

/-- A nested clipped cutoff outside radius `y` forces a discrepancy at
one of the two boundary ranks. This applies to the uniform chain and to
designated rows once their nesting condition is supplied. -/
theorem cut_tail_of_boundary {B L y : ℕ} {P : ℤ → Prop}
    (nested : ∀ j, -(B : ℤ) < j - 1 → j ≤ L → P j → P (j - 1))
    (hy : y < (cut P (-(B : ℤ)) L).natAbs) :
    (y < L ∧ P ((y : ℤ) + 1)) ∨ (y < B ∧ ¬ P (-(y : ℤ))) := by
  let T := cut P (-(B : ℤ)) L
  have hT₁ : -(B : ℤ) ≤ T := by unfold T cut; omega
  have hT₂ : T ≤ L := by
    unfold T cut
    have card := card_filter_le (Ioc (-(B : ℤ)) (L : ℤ)) P
    rw [Int.card_Ioc] at card
    omega
  have h : T < -(y : ℤ) ∨ (y : ℤ) + 1 ≤ T := by
    change y < T.natAbs at hy
    omega
  rcases h with h | h
  · right
    have yB : y < B := by omega
    refine ⟨yB, ?_⟩
    intro accept
    have e := (le_cut nested (j := -(y : ℤ)) (by omega) (by omega)).mpr accept
    change -(y : ℤ) ≤ T at e
    omega
  · left
    have yL : y < L := by omega
    refine ⟨yL, (le_cut nested (j := (y : ℤ) + 1) (by omega) (by omega)).mp ?_⟩
    exact h

/-- Bound a cutoff moment by boundary-layer probabilities under a nested
test. The two layer bounds can use different comparisons with the original
family and the score tail. -/
theorem modified_moment_of_boundary {n m B L M : ℕ} (P : Equiv.Perm (Fin n) → ℤ → Prop)
    (nested : ∀ σ ∈ sides n m, ∀ j, -(B : ℤ) < j - 1 → j ≤ L → P σ j → P σ (j - 1))
    (hM : max B L ≤ M) {S C : ℝ} (hS : 1 ≤ S) (hC : 0 ≤ C) (k : ℕ)
    (tail : ∀ y < M,
      (avg n m (fun σ => if y < L ∧ P σ ((y : ℤ) + 1) then 1 else 0) +
       avg n m (fun σ => if y < B ∧ ¬ P σ (-(y : ℤ)) then 1 else 0)) *
        (1 + y / S) ^ (k + 2) ≤ C) :
    avg n m (fun σ => |(cut (P σ) (-(B : ℤ)) L : ℝ)| ^ (k + 1)) ≤
      2 * (k + 1) * C * S ^ (k + 1) := by
  let T := fun σ => cut (P σ) (-(B : ℤ)) L
  have abs_bound (σ : Equiv.Perm (Fin n)) : (T σ).natAbs ≤ M := by
    have a : -(B : ℤ) ≤ T σ := by unfold T cut; omega
    have b : T σ ≤ L := by
      unfold T cut
      have card := card_filter_le (Ioc (-(B : ℤ)) (L : ℤ)) (P σ)
      rw [Int.card_Ioc] at card
      omega
    have hB := (le_max_left B L).trans hM
    have hL := (le_max_right B L).trans hM
    omega
  refine modified_moment_of_tail T abs_bound hS hC k ?_
  intro y hy
  have h : avg n m (fun σ => if y < (T σ).natAbs then 1 else 0) ≤
      avg n m (fun σ => if y < L ∧ P σ ((y : ℤ) + 1) then 1 else 0) +
      avg n m (fun σ => if y < B ∧ ¬ P σ (-(y : ℤ)) then 1 else 0) := by
    rw [← avg_add]
    apply avg_mono
    intro σ hσ
    by_cases e : y < (T σ).natAbs
    · obtain hp | hn := cut_tail_of_boundary (nested σ hσ) e
      · rw [ite_eq_left e, ite_eq_left hp]
        exact le_add_of_nonneg_right (by split <;> norm_num)
      · rw [ite_eq_left e, ite_eq_left hn]
        exact le_add_of_nonneg_left (by split <;> norm_num)
    · rw [ite_eq_right e]
      exact add_nonneg (by split <;> norm_num) (by split <;> norm_num)
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (tail y hy)

end Last
