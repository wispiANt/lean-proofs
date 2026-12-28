module

public import Joined.Last.LevelsD
public import Joined.Tree.CurvatureSliceMoments
public import Joined.Tree.DeletedRejectionLinear

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

/-- Given a filled row of size k and an original count j of retained
labels, the subset kept from that row is uniform and the deleted
part is independent. This is the conditional score at that count. -/
theorem deleted_linear_score_given_count {α : Type*} [DecidableEq α]
    (Y D : Finset α) (hDY : Disjoint Y D) (k j t : ℕ)
    (hY : Y.card = k) (hj : j ≤ k) (ht : t ≤ D.card) (c : α → ℝ) :
    (𝔼 U ∈ Y.powersetCard j, 𝔼 V ∈ D.powersetCard t, ∑ x ∈ U∪V, c x) =
      (j : ℝ)/k*(∑ x ∈ Y, c x)+(t : ℝ)/D.card*(∑ x ∈ D, c x) := by
  have hU : (Y.powersetCard j).Nonempty := powersetCard_nonempty.mpr (hY.symm ▸ hj)
  have hV : (D.powersetCard t).Nonempty := powersetCard_nonempty.mpr ht
  calc
    _ = 𝔼 U ∈ Y.powersetCard j, 𝔼 V ∈ D.powersetCard t, ((∑ x ∈ U, c x)+(∑ x ∈ V, c x)) := by
      refine expect_congr rfl fun U hU => expect_congr rfl fun V hV => ?_
      exact sum_union (hDY.mono (mem_powersetCard.mp hU).1 (mem_powersetCard.mp hV).1)
    _ = _ := by
      simp_rw [expect_add_distrib,expect_const hU,expect_const hV]
      change smean Y j (fun U => ∑ x ∈ U, c x)+smean D t (fun V => ∑ x ∈ V, c x) = _
      rw [smean_linear (hY.symm ▸ hj),smean_linear ht,hY]

/-- Averaging over the original retained-label count leaves only the
centered score on the filled row, multiplied by the surviving fraction. -/
theorem deleted_linear_score_regression {α : Type*} [DecidableEq α] {Ω : Type*}
    (A D Y : Finset α) (hDY : Disjoint Y D) (k : ℕ) (hk : 0 < k) (hkA : k ≤ A.card)
    (hY : Y.card = k) (S : Finset Ω) (j t : Ω → ℕ)
    (hj : ∀ u ∈ S, j u ≤ k) (ht : ∀ u ∈ S, t u ≤ D.card)
    (hjmean : (𝔼 u ∈ S, (j u : ℝ)) = (k : ℝ)*A.card/(A.card+D.card))
    (htmean : (𝔼 u ∈ S, (t u : ℝ)) = (k : ℝ)*D.card/(A.card+D.card))
    (c : α → ℝ) (hc : (∑ x ∈ A, c x)+(∑ x ∈ D, c x) = 0) :
    (𝔼 u ∈ S, 𝔼 U ∈ Y.powersetCard (j u), 𝔼 V ∈ D.powersetCard (t u), ∑ x ∈ U∪V, c x) =
      ((A.card : ℝ)/(A.card+D.card))*(∑ x ∈ Y, (c x-(∑ y ∈ A, c y)/(A.card : ℝ))) := by
  rw [expect_congr rfl fun u hu => deleted_linear_score_given_count Y D hDY k (j u) (t u)
    hY (hj u hu) (ht u hu) c]
  simp only [expect_add_distrib,← expect_mul,← expect_div,hjmean,htmean]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hY]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hA' : (A.card : ℝ) ≠ 0 := by exact_mod_cast (show 0 < A.card by omega).ne'
  by_cases hD : D.card = 0
  · have hD' : D = ∅ := card_eq_zero.mp hD
    simp only [hD',sum_empty,card_empty,Nat.cast_zero,zero_div,zero_mul,add_zero] at hc ⊢
    rw [hc]
    field_simp
    ring
  · have hD' : (D.card : ℝ) ≠ 0 := by exact_mod_cast hD
    have ht : (A.card : ℝ)+(D.card : ℝ) ≠ 0 := by positivity
    rw [show (∑ x ∈ D, c x) = -(∑ x ∈ A, c x) by linarith only [hc]]
    field_simp
    ring

end WindowTree
