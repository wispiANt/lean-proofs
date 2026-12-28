module

public import Joined.Tree.PoolEntropy
public import Joined.Tree.PoolNatTransport

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

theorem poolRepairable_budget_mono {m n b k l d e : ℕ} {A : Finset (RowPair m n)}
    {U : RowPair m n} (hde : d ≤ e) (h : poolRepairable b k l d A U) :
    poolRepairable b k l e A U := by
  obtain ⟨X, hX, Y, hY, hd⟩ := h
  exact ⟨X,hX,Y,hY,hd.trans hde⟩

/-- Exponential half of §25.1. The threshold and exponent are uniform
in the two ambient sizes, ranks, and number of rows. -/
theorem bad_pool_exponential (q : ℕ) (hq : 2 ≤ q) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧
      ∀ {m n k l b budget : ℕ}, 0 < k → 0 < l → 8 ≤ b →
        b*k ≤ m → b*l ≤ n → b / q ≤ budget →
        ∀ A : Finset (RowPair m n),
        PartIncreasing k l (fun X => -(if X ∉ A then (1 : ℝ) else 0)) →
        let δ := density (productSlice m n k l) (· ∉ A)
        δ ≤ δ₀ →
        (𝔼 U ∈ productSlice m n (b*k) (b*l),
          if ¬ poolRepairable b k l budget A U then (1 : ℝ) else 0) ≤ δ^(c * b) := by
  obtain ⟨κ, hκ, hrepair⟩ := nat_small_density_repair q hq
  let δ₀ : ℝ := (1/2 : ℝ)^(2/κ)
  refine ⟨κ/2, δ₀, by positivity, by dsimp [δ₀]; positivity, ?_⟩
  intro m n k l b budget hk hl hb hm hn hbudget A hshift δ hδ
  let S := productSlice m n (b*k) (b*l)
  let T := productSlice m n k l
  let E := S.filter (fun U => ¬ poolRepairable b k l budget A U)
  let B := T.filter (· ∉ A)
  let F := natRejection k l A
  have hF (X Y : Finset ℕ) : F X Y = 0 ∨ F X Y = 1 := by
    unfold F natRejection
    split <;> simp
  have hδeq : density T (· ∈ B) = δ := by
    change density T (· ∈ T.filter (· ∉ A)) = density T (· ∉ A)
    rw [density, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]
    rfl
  have hsmall : (density T (· ∈ B))^(κ/2) ≤ 1/2 := by
    rw [hδeq]
    have hnonneg : 0 ≤ δ := by unfold δ density; positivity
    refine (Real.rpow_le_rpow hnonneg hδ (by positivity)).trans_eq ?_
    dsimp [δ₀]
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (1 : ℝ)/2),
      show (2/κ)*(κ/2) = 1 by field_simp, Real.rpow_one]
  have hhit (U : RowPair m n) (hU : U ∈ E) :
      κ ≤ density (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∈ B) := by
    obtain ⟨hUS, hfail⟩ := mem_filter.mp hU
    obtain ⟨hU1, hU2⟩ := mem_product.mp hUS
    have hsub : U.1.powersetCard k ×ˢ U.2.powersetCard l ⊆ T :=
      product_subset_product (powersetCard_mono (subset_univ _)) (powersetCard_mono (subset_univ _))
    have hfilter :
        (U.1.powersetCard k ×ˢ U.2.powersetCard l).filter (· ∈ B) =
          (U.1.powersetCard k ×ˢ U.2.powersetCard l).filter (· ∉ A) := by
      ext Y
      simp only [mem_filter, B]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub h.1, h.2⟩⟩
    have heq : density (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∈ B) =
        density (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∉ A) := by
      unfold density
      rw [hfilter]
    rw [heq]
    by_contra! hmiss
    apply hfail
    apply poolRepairable_budget_mono hbudget
    apply poolRepairable_of_natRepair
    refine hrepair k l hk hl F hF hb ?_ ?_ (natRejection_increasing A U hshift) ?_
    · simpa [liftNat] using (mem_powersetCard.mp hU1).2
    · simpa [liftNat] using (mem_powersetCard.mp hU2).2
    · exact (natRejection_density A U).trans_le hmiss.le
  have h := pool_event_entropy hk hl (show 0 < b by omega) hm hn E B
      (filter_subset _ _) (filter_subset _ _) κ hκ hhit hsmall
  change density S (· ∈ E) ≤ (density T (· ∈ B))^(κ * b / 2) at h
  rw [hδeq] at h
  have hE' : S.filter (· ∈ E) = E := by rw [filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]
  rw [expect_indicator_eq]
  change (E.card : ℝ) / S.card ≤ δ^((κ/2)*b)
  unfold density at h
  rw [hE'] at h
  rw [show κ / 2 * (b : ℝ) = κ * b / 2 by ring]
  exact h

end WindowTree
