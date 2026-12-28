module

public import Joined.PrefixRectangleDomination

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The expected linear score of a uniform fixed-size subset of a
population is its sampling fraction times the population score. -/
theorem uniform_subset_score_mean {n k : ℕ} (P : Row n) (hk : k ≤ P.card) (c : Fin n → ℝ) :
    (𝔼 A ∈ P.powersetCard k, score c A) = ((k : ℝ)/P.card)*score c P := by
  classical
  let S := P.powersetCard k
  have hS : S.Nonempty := powersetCard_nonempty.mpr hk
  by_cases hP : P.Nonempty
  · let p := ((P.card-1).choose (k-1) : ℝ)/S.card
    have hHit (x : Fin n) (hx : x ∈ P) (hk₀ : 0 < k) :
        (𝔼 A ∈ S, if x ∈ A then (1 : ℝ) else 0) = p := by
      have H := card_filter_powersetCard_subset {x} P k (singleton_subset_iff.mpr hx)
        (by simpa using (show 1 ≤ k by omega))
      simp only [singleton_subset_iff,card_singleton] at H
      rw [expect_eq_sum_div_card,← sum_filter, sum_const,nsmul_eq_mul,mul_one,H]
    by_cases h0 : k = 0
    · subst k
      simp [S,score]
    · have hMass : (P.card : ℝ)*p = k := by
        have hSum (A : Row n) (hA : A ∈ S) : (∑ x ∈ P, if x ∈ A then (1 : ℝ) else 0) = k := by
          rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powersetCard.mp hA).1,
            sum_const,nsmul_eq_mul,mul_one,(mem_powersetCard.mp hA).2]
        have H := expect_congr (s := S) rfl hSum
        rw [expect_sum_comm,expect_const hS] at H
        rw [sum_congr rfl (fun x hx => hHit x hx (by omega)),sum_const,nsmul_eq_mul] at H
        exact H
      have hFrac : p = (k : ℝ)/P.card := (eq_div_iff (by
        exact_mod_cast (card_pos.mpr hP).ne')).mpr (by rwa [mul_comm])
      have hScore (A : Row n) (hA : A ∈ S) :
          score c A = ∑ x ∈ P, c x*(if x ∈ A then (1 : ℝ) else 0) := by
        simp only [score,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
          inter_eq_right.mpr (mem_powersetCard.mp hA).1]
      rw [expect_congr (s := S) rfl hScore,expect_sum_comm]
      simp only [← mul_expect]
      rw [sum_congr rfl (fun x hx => congrArg (fun y : ℝ => c x*y) (hHit x hx (by omega))),
        ← sum_mul,hFrac]
      unfold score
      ring
  · have he : P = ∅ := not_nonempty_iff_eq_empty.mp hP
    have h0 : k = 0 := by rw [he,card_empty] at hk; omega
    subst P
    subst k
    simp [score]

/-- A centered linear score on the terminal slice is multiplied by
the remaining-population fraction when conditioned on a prefix. -/
theorem centered_score_prefix_tower {n k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n)
    (e : Equiv.Perm (Fin n)) (c : Fin n → ℝ) (hc : ∑ x, c x = 0) (hk : k < n) :
    finiteHistoryAverage (fun _ => 1) (fun p => score c (orderedPrefix p l))
      (finiteOrderHistory k) e =
    ((n-l : ℕ) : ℝ)/((n-k : ℕ) : ℝ)*score c (orderedPrefix e k) := by
  classical
  let X := orderedPrefix e k
  have hX : X.card = k := prefix_permutation_card e hk.le
  have hC : Xᶜ.card = n-k := by rw [card_compl,Fintype.card_fin,hX]
  have hSplit : score c Xᶜ = -score c X := by
    have H := sum_union (s₁ := X) (s₂ := Xᶜ) (f := c) disjoint_compl_right
    rw [union_compl,hc] at H
    change 0 = score c X+score c Xᶜ at H
    linarith
  rw [finite_history_unweighted_expect]
  have H := order_history_terminal_uniform hkl hl e (score c)
  calc
    _ = 𝔼 Y ∈ (slice n l).filter (X ⊆ ·), score c Y :=
      (expect_congr (by ext p; simp only [mem_filter]) (fun _ _ => rfl)).trans H
    _ = 𝔼 A ∈ Xᶜ.powersetCard (l-k), score c (X ∪ A) :=
      expect_supersets_by_extensions X hX hkl (score c)
    _ = _ := by
      have hSet : (Xᶜ.powersetCard (l-k)).Nonempty := powersetCard_nonempty.mpr (by rw [hC]; omega)
      have hS (A : Row n) (hA : A ∈ Xᶜ.powersetCard (l-k)) :
          score c (X ∪ A) = score c X+score c A :=
        sum_union (disjoint_compl_right.mono_right (mem_powersetCard.mp hA).1)
      rw [expect_congr rfl hS,expect_add_distrib,expect_const hSet,
        uniform_subset_score_mean Xᶜ (by rw [hC]; omega) c,hSplit,hC]
      rw [Nat.cast_sub hl,Nat.cast_sub hk.le,Nat.cast_sub hkl]
      have hNe : (n : ℝ)-(k : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
      field_simp
      ring

end WindowRanks
