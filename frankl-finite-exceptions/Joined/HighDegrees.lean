module

public import Joined.Last.LevelsD

@[expose] public section

open Finset Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowSlices

variable {α : Type*} [DecidableEq α]

private theorem projection_zero_of_orthogonal {I : Finset α} {k d i : ℕ}
    (hi : i < d) {g : E I k} (hg : g ∈ (V I k d)ᗮ) :
    pr I k i g = 0 := by
  let z := pr I k i g
  have hz : z ∈ L I k i := pr_mem g
  have hzV : z ∈ V I k d := V_mono (by omega : i + 1 ≤ d) hz.1
  have horth := (Submodule.mem_orthogonal _ g).mp hg z hzV
  have hsym := pr_symm (I := I) (A := k) (j := i) g z
  rw [pr_of_mem hz, ite_eq_left rfl] at hsym
  change ⟪z, z⟫_ℝ = ⟪g, z⟫_ℝ at hsym
  have hzero : ⟪g,z⟫_ℝ = 0 := inner_eq_zero_symm.mp horth
  rw [hzero, real_inner_self_eq_norm_sq] at hsym
  change z = 0
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])

/-- Disjoint averaging on ranks k with degrees below d removed, uniformly as k/m tends to zero. -/
theorem high_degree_disjoint {I : Finset α} {k d : ℕ} (hk : k + k ≤ I.card) (hm : k < I.card)
    (g : Finset α → ℝ) (hg : res I k g ∈ (V I k d)ᗮ) :
    ms I k (dis I k g) ≤
      (((k : ℝ) / (I.card - k : ℕ)) ^ (2 * d)) * ms I k g := by
  let q : ℝ := (k : ℝ) / (I.card - k : ℕ)
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : k ≤ I.card - k)) (by positivity)
  rw [ms_dis hk, ms_split, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  change tsq k k I.card j * ‖pr I k j (res I k g)‖ ^ 2 ≤
    q ^ (2 * d) * ‖pr I k j (res I k g)‖ ^ 2
  by_cases hj : j < d
  · rw [projection_zero_of_orthogonal hj hg, norm_zero]
    simp
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hc : cf I.card k k j ≤ q ^ j := cf_le hk hm
    calc
      _ = (cf I.card k k j) ^ 2 := by simp [tsq, sq]
      _ ≤ (q ^ j) ^ 2 := pow_le_pow_left₀ (cf_nonneg _ _ _ _) hc _
      _ = q ^ (2 * j) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_of_le_one hq0 hq1 (by omega)

end WindowSlices
