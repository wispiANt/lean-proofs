module

public import Joined.Last.LevelsF

@[expose] public section

universe u v w

open Finset
open scoped BigOperators InnerProductSpace

namespace WindowSlices

variable {α : Type u} [decAlpha : DecidableEq α] {I : Finset α} {k l i : ℕ}

/-- Disjoint averaging takes each orthogonal degree to the same degree. -/
theorem disjoint_preserves_degree (hkl : k + l ≤ I.card)
    {g : Last.Lev.E I l} (hg : g ∈ Last.Lev.L I l i) :
    Last.Lev.D I k l g ∈ Last.Lev.L I k i := by
  refine ⟨Last.Lev.D_mem hkl hg.1, ?_⟩
  change Last.Lev.D I k l g ∈ (Last.Lev.V I k i)ᗮ
  apply (Submodule.mem_orthogonal _ _).2
  intro v hv
  have h := Last.Lev.D_adj (by omega : l + k ≤ I.card) v g
  rw [(Submodule.mem_orthogonal _ g).mp hg.2 _ (Last.Lev.D_mem (by omega) hv), mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by
    exact_mod_cast (Nat.choose_pos (by omega : l ≤ I.card - k)).ne')

/-- Squared multiplier for disjoint averaging, using the uniform mean-square norms. -/
theorem disjoint_multiplier (hkl : k + l ≤ I.card) {g : Finset α → ℝ}
    (hg : Last.Level I l i g) :
    Last.Lev.ms I k (Last.disMean I l g) =
      Last.fall I.card k l i * Last.fall I.card l k i * Last.Lev.ms I l g := by
  rw [Last.disMean_eq, Last.Lev.ms_dis hkl, Last.Lev.ms_eq]
  have hpr := Last.Lev.level_mem hg
  let x := Last.Lev.res I l g
  by_cases hi : i ∈ range (l + 1)
  · rw [Finset.sum_eq_single i]
    · rw [Last.Lev.pr_of_mem hpr, ite_eq_left rfl, mul_div_assoc]
      simp [Last.Lev.tsq, Last.Lev.cf, Last.fall, mul_comm]
    · intro j _ hji
      rw [Last.Lev.pr_of_mem hpr, ite_eq_right hji.symm, norm_zero, zero_pow (by decide), mul_zero]
    · exact fun h => (h hi).elim
  · have hx : x = 0 := by
      rw [← Last.Lev.pr_sum x]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Last.Lev.pr_of_mem hpr, ite_eq_right (ne_of_mem_of_not_mem hj hi).symm]
    change _ = _ * (‖x‖ ^ 2 / _)
    simp [show Last.Lev.res I l g = 0 from hx, hx]

/-- Equal ranks give a signed pointwise scalar. -/
theorem disjoint_scalar (hkk : k + k ≤ I.card) {g : Finset α → ℝ}
    (hg : Last.Level I k i g) :
    ∀ X ∈ I.powersetCard k,
      Last.disMean I k g X = (-1) ^ i * Last.fall I.card k k i * g X :=
  Last.level_a_same hkk hg

end WindowSlices
