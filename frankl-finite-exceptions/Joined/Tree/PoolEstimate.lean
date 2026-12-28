module

public import Joined.Tree.PoolFailure

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Keep the instance proof identical in the standalone challenge. -/
theorem poolExpectCharZero : CharZero ℝ := by
  infer_instance

/-- Conditional density of the exchange interior in one pool. -/
noncomputable def poolInteriorMass {m n : ℕ} (k l J : ℕ) (A : Finset (RowPair m n))
    (U : RowPair m n) : ℝ := by
  classical
  letI : CharZero ℝ := poolExpectCharZero
  exact 𝔼 Y ∈ U.1.powersetCard k ×ˢ U.2.powersetCard l,
    if interiorRejected k l J A Y then 1 else 0

/-- Full slice density of the exchange interior. -/
noncomputable def interiorMass {m n : ℕ} (k l J : ℕ) (A : Finset (RowPair m n)) : ℝ := by
  classical
  exact density (productSlice m n k l) (interiorRejected k l J A)

/-- Conditional-mean kernel and its unconditional mean for the interior
indicator in §25.1. The same operator occurs in the degree calculation. -/
theorem poolInterior_average {m n k l b J : ℕ} (hb : 0 < b)
    (hm : b * k ≤ m) (hn : b * l ≤ n) (A : Finset (RowPair m n)) :
    (𝔼 U ∈ productSlice m n (b * k) (b * l), poolInteriorMass k l J A U) =
      interiorMass k l J A := by
  classical
  let i : Fin b := ⟨0, hb⟩
  let f (Y : RowPair m n) := if interiorRejected k l J A Y then (1 : ℝ) else 0
  calc
    _ = 𝔼 U ∈ productSlice m n (b * k) (b * l),
        𝔼 X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2, f (packedRow X i) :=
      expect_congr rfl fun U hU => (pool_partition_product_row hU i f).symm
    _ = 𝔼 π, f (permutedRows (rowBlock hm) (rowBlock hn) π i) :=
      product_pool_partition_average hm hn (fun X => f (packedRow X i))
    _ = 𝔼 Y ∈ productSlice m n k l, f Y :=
      permutedRow_product (rowBlock_mem hm) (rowBlock_mem hn) i f
    _ = _ := expect_indicator_eq _ _

private theorem expect_eq_weighted {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    (𝔼 x ∈ S, f x) = ∑ x ∈ S, (S.card : ℝ)⁻¹ * f x := by
  rw [expect_eq_sum_div_card, ← mul_sum, div_eq_inv_mul]

private theorem uniform_weight_mass {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty) :
    (∑ _x ∈ S, (S.card : ℝ)⁻¹) = 1 := by
  have hp : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp [nsmul_eq_mul, hp]

/-- The finite probability estimate of §25.1 with the spectral variance
budget isolated. The pool law and failure predicate are the actual
two-part experiment and bounded-exchange partition test. -/
theorem poolFailure_from_interior_variance {m n b k l J budget : ℕ}
    (hb : 0 < b) (hm : b * k ≤ m) (hn : b * l ≤ n) (hJ : J ≤ budget)
    (A : Finset (RowPair m n))
    (hshift : PartIncreasing k l (fun X => -(if X ∉ A then (1 : ℝ) else 0))) (V : ℝ)
    (hV : (𝔼 U ∈ productSlice m n (b * k) (b * l),
      (poolInteriorMass k l J A U - interiorMass k l J A)^2) ≤ V) :
    (𝔼 U ∈ productSlice m n (b * k) (b * l),
        if ¬ poolRepairable b k l budget A U then (1 : ℝ) else 0) ≤
      16 * (b : ℝ)^2 * V + 18 * (b : ℝ)^2 * (density (productSlice m n k l) (· ∉ A))^2 := by
  classical
  let S := productSlice m n (b * k) (b * l)
  let δ := density (productSlice m n k l) (· ∉ A)
  let μ := interiorMass k l J A
  let u (U : RowPair m n) := poolInteriorMass k l J A U
  let P (U : RowPair m n) := poolPartitions b k U.1 ×ˢ poolPartitions b l U.2
  let reject (X : (Fin b → Row m) × (Fin b → Row n)) :=
    (univ.filter fun i => packedRow X i ∉ A).card
  let intr (X : (Fin b → Row m) × (Fin b → Row n)) :=
    (univ.filter fun i => interiorRejected k l J A (packedRow X i)).card
  let p (U : RowPair m n) := 𝔼 X ∈ P U, if 2 ≤ reject X then (1 : ℝ) else 0
  have hS : S.Nonempty := nonempty_product.mpr ⟨powersetCard_nonempty.mpr (by simpa using hm),
    powersetCard_nonempty.mpr (by simpa using hn)⟩
  have hμ : μ ≤ δ := by
    have hsub : (productSlice m n k l).filter (interiorRejected k l J A) ⊆
        (productSlice m n k l).filter (· ∉ A) := by
      intro X hX
      obtain ⟨hs, hi⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hs, hi X hs (by simp [rowRepairCost])⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
  have hcert (U : RowPair m n) (hU : U ∈ S) (hfail : ¬ poolRepairable b k l budget A U)
      (hp : p U ≤ 1 / 2) : 1 / (2 * (b : ℝ)) ≤ u U := by
    obtain ⟨hU1, hU2⟩ := mem_product.mp hU
    have hPU : (P U).Nonempty := nonempty_product.mpr
      ⟨poolPartitions_nonempty hU1, poolPartitions_nonempty hU2⟩
    have hpin : (∑ X ∈ (P U).filter (fun X => 2 ≤ reject X), ((P U).card : ℝ)⁻¹) ≤ 1 / 2 := by
      rw [sum_filter]
      simp only [p, expect_eq_weighted] at hp
      convert hp using 1
      exact sum_congr rfl fun X _ => by split_ifs <;> simp
    have hinter (X : (Fin b → Row m) × (Fin b → Row n)) (hX : X ∈ P U)
        (hXr : reject X ≤ 1) : 1 ≤ intr X := by
      obtain ⟨i, hi⟩ := failedPartition_has_interior hJ A U X hX hfail hXr
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hlow := conditionalInterior_lower (P U) (fun _ => ((P U).card : ℝ)⁻¹) reject intr
      (b : ℝ) (by exact_mod_cast hb) (fun _ _ => by positivity) (uniform_weight_mass _ hPU)
      hpin hinter
    have hsum :
        (∑ X ∈ P U, ((P U).card : ℝ)⁻¹ * (intr X : ℝ)) = (b : ℝ) * u U := by
      rw [← expect_eq_weighted]
      have heq (X : (Fin b → Row m) × (Fin b → Row n)) :
          (intr X : ℝ) = ∑ i : Fin b, if interiorRejected k l J A (packedRow X i) then (1 : ℝ) else 0 :=
        (sum_boole _ _).symm
      simp_rw [heq, expect_sum_comm]
      have hsame (i : Fin b) :
          (𝔼 X ∈ P U, if interiorRejected k l J A (packedRow X i) then (1 : ℝ) else 0) = u U :=
        pool_partition_product_row hU i (fun Y => if interiorRejected k l J A Y then 1 else 0)
      rw [sum_congr rfl (fun i _ => hsame i)]
      simp [nsmul_eq_mul]
    rw [hsum, mul_div_cancel_left₀ _ (by exact_mod_cast hb.ne' : (b : ℝ) ≠ 0)] at hlow
    exact hlow
  have htwo : (∑ U ∈ S, (S.card : ℝ)⁻¹ * p U) ≤ (b : ℝ)^2 * δ^2 := by
    rw [← expect_eq_weighted]
    exact pool_twoRejected_bound hm hn A hshift
  have hv : (∑ U ∈ S, (S.card : ℝ)⁻¹ * (u U - μ)^2) ≤ V := by
    rw [← expect_eq_weighted]
    exact hV
  have h := badPool_probability_bound S (fun _ => (S.card : ℝ)⁻¹) p u
    (fun U => ¬ poolRepairable b k l budget A U) (b : ℝ) δ μ ((b : ℝ)^2 * δ^2) V
    (by exact_mod_cast hb) (fun _ _ => by positivity)
    (fun U _ => expect_nonneg fun X _ => by split_ifs <;> norm_num)
    (uniform_weight_mass S hS) hμ htwo hv hcert
  rw [expect_indicator_eq, div_eq_inv_mul]
  change (S.card : ℝ)⁻¹ * ((S.filter fun U => ¬ poolRepairable b k l budget A U).card : ℝ) ≤ _
  have hmass : (∑ U ∈ S.filter (fun U => ¬ poolRepairable b k l budget A U), (S.card : ℝ)⁻¹) =
      (S.card : ℝ)⁻¹ * ((S.filter fun U => ¬ poolRepairable b k l budget A U).card : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [← hmass]
  exact h.trans_eq (by ring)

/-- Substituting the low- and high-degree variance estimates gives the
polynomial part of §25.1, with the degree estimates stated as the input. -/
theorem poolFailure_polynomial {m n b k l J budget : ℕ}
    (hb : 0 < b) (hJpos : 1 ≤ J) (hm : b * k ≤ m) (hn : b * l ≤ n) (hJ : J ≤ budget)
    (A : Finset (RowPair m n))
    (hshift : PartIncreasing k l (fun X => -(if X ∉ A then (1 : ℝ) else 0)))
    (C c : ℝ) :
    let δ := density (productSlice m n k l) (· ∉ A)
    (𝔼 U ∈ productSlice m n (b * k) (b * l),
      (poolInteriorMass k l J A U - interiorMass k l J A)^2) ≤
        C * δ ^ (1 + c) / b + δ / (b : ℝ)^(J + 1) →
    (𝔼 U ∈ productSlice m n (b * k) (b * l),
        if ¬ poolRepairable b k l budget A U then (1 : ℝ) else 0) ≤
      16 * (δ / (b : ℝ)^(J - 1)) + (16 * C) * b * δ ^ (1 + c) + 18 * (b : ℝ)^2 * δ^2 := by
  intro δ hvar
  have h := poolFailure_from_interior_variance hb hm hn hJ A hshift _ hvar
  refine h.trans_eq ?_
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hp : (b : ℝ)^(J + 1) = (b : ℝ)^2 * (b : ℝ)^(J - 1) := by
    rw [← pow_add, show 2 + (J - 1) = J + 1 by omega]
  rw [hp]
  field_simp
  ring

end WindowTree
