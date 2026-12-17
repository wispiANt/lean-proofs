module

public import Kurz.Basic

public noncomputable section
namespace Kurz
open Finset
open scoped Classical

theorem overlap {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
    {S : Finset V} {K L : Space V} {e : ℝ}
    (hx : ∃ x ∈ K, x ∉ L)
    (hk : (((pts K) \ S).card : ℝ) ≤ 2 * e * (pts K).card)
    (hl : ∀ x ∉ L, (∑ u ∈ pts L, ind S (x + u)) ≤ e * (pts L).card) :
    ((pts K ∩ pts L).card : ℝ) ≤ 2 * e * (pts K).card + e * (pts L).card := by
  obtain ⟨x,hx,hxl⟩ := hx
  let T := pts K ∩ pts L
  have hbad : (∑ u ∈ T, if x + u ∉ S then (1 : ℝ) else 0) ≤ 2 * e * (pts K).card := by
    rw [sum_boole]
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (x + ·) ?_ ?_)) hk
    · intro y hy
      obtain ⟨hy,hs⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        K.add_mem hx (mem_filter.mp (mem_inter.mp hy).1).2⟩, hs⟩
    · intro a _ b _ hab
      exact add_left_cancel hab
  have hgood : (∑ u ∈ T, ind S (x + u)) ≤ e * (pts L).card := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right ?_) (hl x hxl)
    intro y _ _
    unfold ind
    split <;> norm_num
  refine le_trans (le_of_eq ?_) (add_le_add hbad hgood)
  rw [← sum_add_distrib]
  have h (u : V) : (if x + u ∉ S then (1 : ℝ) else 0) + ind S (x + u) = 1 := by
    by_cases hu : x + u ∈ S <;> simp [ind, hu]
  simp_rw [h]
  simp [T]

end Kurz
