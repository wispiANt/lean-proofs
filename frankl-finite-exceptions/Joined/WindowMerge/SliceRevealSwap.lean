module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Joined.Last.Levels

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowMerge

private theorem swap_maps_finset {Λ : Type*} [DecidableEq Λ]
    (S : Finset Λ) {i j : Λ} (h : i ∈ S ↔ j ∈ S) :
    S.map (Equiv.swap i j).toEmbedding = S := by
  ext a
  rw [mem_map_equiv,Equiv.symm_swap]
  by_cases hi : a = i
  · subst a
    rw [Equiv.swap_apply_left]
    exact h.symm
  · by_cases hj : a = j
    · subst a
      rw [Equiv.swap_apply_right]
      exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Given the next selected label, the uniformly chosen completion
is uniform on the remaining slice. Coupling the completions for
two next labels by their transposition preserves the score-Lipschitz
bound on the conditional means. -/
theorem slice_next_conditional_swap {Λ : Type*} [DecidableEq Λ]
    (U : Finset Λ) (m : ℕ) (hm : m < U.card)
    (F : Finset Λ → ℝ) (v : Λ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ i ∈ U, ∀ j ∈ U, ∀ S ⊆ U,
      i ∉ S → j ∉ S → S.card = m →
      |F (insert i S)-F (insert j S)| ≤ C*|v i-v j|) :
    ∀ i ∈ U, ∀ j ∈ U,
      |Last.Lev.realExpect ((U.erase i).powersetCard m) (fun S => F (insert i S)) -
        Last.Lev.realExpect ((U.erase j).powersetCard m) (fun S => F (insert j S))| ≤ C*|v i-v j| := by
  intro i hi j hj
  change |(𝔼 S ∈ (U.erase i).powersetCard m, F (insert i S))-
    (𝔼 S ∈ (U.erase j).powersetCard m, F (insert j S))| ≤ C*|v i-v j|
  let e := Equiv.swap i j
  have hU : U.map e.toEmbedding = U := swap_maps_finset U ⟨fun _ => hj,fun _ => hi⟩
  have hr : ((U.erase i).powersetCard m).map
      (Finset.mapEmbedding e.toEmbedding).toEmbedding = (U.erase j).powersetCard m := by
    rw [← powersetCard_map,map_erase,hU]
    simp [e]
  have he : (𝔼 T ∈ (U.erase j).powersetCard m, F (insert j T)) =
     𝔼 S ∈ (U.erase i).powersetCard m, F (insert j (S.map e.toEmbedding)) := by
    rw [← hr]
    simp only [expect_eq_sum_div_card,Finset.sum_map,Finset.card_map]
    rfl
  rw [he,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  have hne : ((U.erase i).powersetCard m).Nonempty :=
    powersetCard_nonempty.2 (by rw [card_erase_of_mem hi]; omega)
  rw [← expect_const hne (C*|v i-v j|)]
  refine expect_le_expect fun S hS => ?_
  obtain ⟨hs,hcard⟩ := mem_powersetCard.1 hS
  have hni : i ∉ S := fun h => (mem_erase.1 (hs h)).1 rfl
  by_cases hjs : j ∈ S
  · have hswap : insert j (S.map e.toEmbedding) = insert i S := by
      calc
        _ = (insert i S).map e.toEmbedding := by rw [map_insert]; simp [e]
        _ = _ := swap_maps_finset (insert i S) (by simp [hjs])
    rw [hswap,sub_self,abs_zero]
    exact mul_nonneg hC (abs_nonneg _)
  · rw [swap_maps_finset S ⟨fun h => (hni h).elim,fun h => (hjs h).elim⟩]
    exact hF i hi j hj S (hs.trans (erase_subset _ _)) hni hjs hcard

end WindowMerge
