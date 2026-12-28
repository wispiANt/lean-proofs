module

public import FixedProof.Last.Proj

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

private theorem variance_factor_le_one {M a : ℕ} (hM : 1 < M) (ha : a ≤ M) :
    vfac M a ≤ 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ap
  · simp [vfac]
  have M1 : (1 : ℝ) < M := by exact_mod_cast hM
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ap
  have aM : (a : ℝ) ≤ M := by exact_mod_cast ha
  unfold vfac
  rw [div_le_one (by positivity)]
  exact mul_le_mul aM (by linarith) (sub_nonneg.mpr aM) (by positivity)

set_option maxHeartbeats 600000 in
/-- The score second moment on a fixed rank of the uniform chain
is bounded by the squared norm of its centred coefficients. -/
theorem chain_score_variance {n m d : ℕ} (mi : 1 < m) (mo : 1 < n - m)
    {c : Fin n → ℝ} (hcent : Centred m c) (k : ℕ) :
    avg n m (fun σ => lin c (chain m d σ k) ^ 2) ≤ normSq c := by
  let X := start n m d k
  have hm : m ≤ n := by omega
  have kI : (X ∩ inside n m).card ≤ m := (card_le_card inter_subset_right).trans_eq (card_inside hm)
  have kO : (X \ inside n m).card ≤ n - m := by
    rw [← card_outside hm]
    apply card_le_card
    intro x hx
    exact mem_compl.mpr (mem_sdiff.mp hx).2
  simp only [chain_eq, sq]
  rw [cov_all mi mo X c hcent]
  unfold normSq
  rw [split_sides (m := m) (fun x => c x ^ 2)]
  simp only [sq]
  have si : 0 ≤ ∑ x ∈ inside n m, c x * c x := sum_nonneg fun _ _ => mul_self_nonneg _
  have so : 0 ≤ ∑ x ∈ (inside n m)ᶜ, c x * c x := sum_nonneg fun _ _ => mul_self_nonneg _
  have A := mul_le_mul_of_nonneg_right (variance_factor_le_one mi kI) si
  have B := mul_le_mul_of_nonneg_right (variance_factor_le_one mo kO) so
  simpa only [one_mul] using add_le_add A B

end Last
