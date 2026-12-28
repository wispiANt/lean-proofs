module

public import Joined.Tree.CurvatureSharedLabel
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset WindowSlices LastTools
open scoped BigOperators

namespace WindowTree

/-- The absent-label conditional mean in the bit projection is the
mean on the actual slice with that label erased. -/
theorem curvature_absent_label_mean {α : Type*} [DecidableEq α]
    (A : Finset α) (k : ℕ) (hk : k < A.card) (y : α) (hy : y ∈ A) (f : Finset α → ℝ) :
    smean A k (fun X => if y ∉ X then f X else 0)/(1-(k : ℝ)/A.card) =
      smean (A.erase y) k f := by
  let S := A.powersetCard k
  let T := (A.erase y).powersetCard k
  have hT : S.filter (fun X => y ∉ X) = T := by
    ext X
    simp only [T,S,mem_filter,mem_powersetCard,subset_erase]
    tauto
  have hp : (𝔼 X ∈ S, if y ∉ X then (1 : ℝ) else 0) = 1-(k : ℝ)/A.card := by
    have h := smean_mem hk.le hy
    change (𝔼 X ∈ S, if y ∈ X then (1 : ℝ) else 0) = (k : ℝ)/A.card at h
    have hS : S.Nonempty := powersetCard_nonempty.mpr hk.le
    rw [← h,show (1 : ℝ)-(𝔼 X ∈ S, if y ∈ X then (1 : ℝ) else 0) =
      (𝔼 X ∈ S, (1-(if y ∈ X then (1 : ℝ) else 0))) by
        rw [expect_sub_distrib,expect_const hS]]
    refine expect_congr rfl fun X _ => ?_
    by_cases hy : y ∈ X <;> simp [hy]
  have hcard : (T.card : ℝ)/(S.card : ℝ) = 1-(k : ℝ)/A.card := by
    rw [← hp,expect_indicator_eq,hT]
  have hTpos : 0 < T.card := card_pos.mpr (powersetCard_nonempty.mpr (by
    rw [card_erase_of_mem hy]
    omega))
  have hSpos : 0 < S.card := card_pos.mpr (powersetCard_nonempty.mpr hk.le)
  rw [← hcard]
  change (𝔼 X ∈ S, if y ∉ X then f X else 0)/(T.card/(S.card : ℝ)) = 𝔼 X ∈ T, f X
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← sum_filter,hT]
  field_simp [show (T.card : ℝ) ≠ 0 by exact_mod_cast hTpos.ne',
    show (S.card : ℝ) ≠ 0 by exact_mod_cast hSpos.ne']

/-- The through-label conditional mean in the bit projection is
the uniform extension of a row from the slice with the label erased. -/
theorem curvature_present_label_mean {α : Type*} [DecidableEq α]
    (A : Finset α) (k : ℕ) (hk : 0 < k) (hA : k ≤ A.card) (y : α) (hy : y ∈ A)
    (f : Finset α → ℝ) :
    smean A k (fun X => if y ∈ X then f X else 0)/((k : ℝ)/A.card) =
      smean (A.erase y) (k-1) (fun X => f (insert y X)) := by
  let S := A.powersetCard k
  let T := S.filter (fun X => y ∈ X)
  let U := (A.erase y).powersetCard (k-1)
  have hmass : (T.card : ℝ)/(S.card : ℝ) = (k : ℝ)/A.card := by
    rw [← expect_indicator_eq]
    exact smean_mem hA hy
  have hnum (f : Finset α → ℝ) : (∑ X ∈ T, f X) = ∑ X ∈ U, f (insert y X) := by
    refine sum_bij' (fun X _ => X.erase y) (fun X _ => insert y X) ?_ ?_ ?_ ?_ ?_
    · intro X hX
      obtain ⟨ha,hyX⟩ := mem_filter.mp hX
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ha
      exact mem_powersetCard.mpr ⟨erase_subset_erase _ hsub,by rw [card_erase_of_mem hyX,hcard]⟩
    · intro X hX
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hX
      have hn : y ∉ X := fun h => notMem_erase _ _ (hsub h)
      have hi : (insert y X).card = k := by rw [card_insert_of_notMem hn,hcard]; omega
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hy (hsub.trans (erase_subset ..)),hi⟩,
        mem_insert_self y X⟩
    · intro X hX
      exact insert_erase (mem_filter.mp hX).2
    · intro X hX
      apply erase_insert
      exact fun h => notMem_erase _ _ ((mem_powersetCard.mp hX).1 h)
    · intro X hX
      rw [insert_erase (mem_filter.mp hX).2]
  have hcard : (T.card : ℝ) = U.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using hnum (fun _ => 1)
  have hS : (S.card : ℝ) ≠ 0 := by exact_mod_cast (powersetCard_nonempty.mpr hA).card_pos.ne'
  have hU : (U.card : ℝ) ≠ 0 := by
    have hpos : 0 < U.card := card_pos.mpr (powersetCard_nonempty.mpr (by
      rw [card_erase_of_mem hy]
      omega))
    exact_mod_cast hpos.ne'
  rw [← hmass]
  change (𝔼 X ∈ S, if y ∈ X then f X else 0)/(T.card/(S.card : ℝ)) = 𝔼 X ∈ U, f (insert y X)
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← sum_filter,hnum,hcard]
  field_simp

end WindowTree
