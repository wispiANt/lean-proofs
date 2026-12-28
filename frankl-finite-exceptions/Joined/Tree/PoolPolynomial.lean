module

public import Joined.Tree.PoolEstimate
public import Joined.Tree.PoolProjectionBound

@[expose] public section

open Finset Window WindowSlices
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Polynomial part of §25.1 on the genuine two-part pool law. The
minimum row size is the threshold supplied by the finite projection
theorem §2.10, increased if necessary to the interior radius. -/
theorem bad_pool_polynomial (J : ℕ) (hJ : 0 < J) :
    ∃ (C c : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧
      ∀ {m n k l b budget : ℕ}, k₀ ≤ k → k₀ ≤ l →
      k + k ≤ m → l + l ≤ n → 0 < b → b*k ≤ m → b*l ≤ n → J ≤ budget →
      ∀ A : Finset (RowPair m n),
      PartIncreasing k l (fun X => -(if X ∉ A then (1 : ℝ) else 0)) →
      let δ := density (productSlice m n k l) (· ∉ A)
      (𝔼 U ∈ productSlice m n (b * k) (b * l),
        if ¬ poolRepairable b k l budget A U then (1 : ℝ) else 0) ≤
        16 * (δ / (b : ℝ)^(J - 1)) + C * b * δ ^ (1 + c) + 18 * (b : ℝ)^2 * δ^2 := by
  obtain ⟨C, c, k₁, hC, hc, proj⟩ := interior_projection_product_target J hJ
  refine ⟨16*C, c, max k₁ J, by positivity, hc, ?_⟩
  intro m n k l b budget hk hl hkm hln hb hm hn hbudget A hshift δ
  let S := productSlice m n k l
  let B := S.filter (interiorRejected k l J A)
  let D := S.filter (· ∉ A)
  let f (X : Row m) (Y : Row n) := if interiorRejected k l J A (X, Y) then (1 : ℝ) else 0
  have hB : B ⊆ (slice m k).product (slice n l) := filter_subset _ _
  have hD : D ⊆ (slice m k).product (slice n l) := filter_subset _ _
  have hBD (XY : RowPair m n) (hXY : XY ∈ B) (UV : RowPair m n)
      (hUV : UV ∈ (slice m k).product (slice n l))
      (hcost : (XY.1 \ UV.1).card + (XY.2 \ UV.2).card ≤ J) : UV ∈ D :=
    mem_filter.mpr ⟨hUV, (mem_filter.mp hXY).2 UV hUV hcost⟩
  have hδ : (D.card : ℝ) / ((m.choose k : ℝ) * n.choose l) = δ := by
    change (D.card : ℝ) / ((m.choose k : ℝ) * n.choose l) = (D.card : ℝ) / S.card
    simp only [S, productSlice, card_product, Nat.cast_mul, Window.slice,
      card_powersetCard, card_univ, Fintype.card_fin]
  have hproj := proj m k n l ((le_max_left k₁ J).trans hk) ((le_max_left k₁ J).trans hl)
    hkm hln B D hB hD hBD
  have hlow : lowPositiveEnergy (univ : Finset (Fin m)) (univ : Finset (Fin n)) k l J f ≤
      C * δ ^ (1 + c) := by
    refine (lowEnergy_le_interiorProjection ((le_max_right k₁ J).trans hk)
      ((le_max_right k₁ J).trans hl) f).trans ?_
    dsimp only at hproj
    rw [hδ] at hproj
    have hv : sliceVector (m := m) (k := k) (n := n) (l := l) f =
        WithLp.toLp ((2 : ℕ) : ENNReal)
          (fun XY : fullSlice m k × fullSlice n l => if (XY.1.val, XY.2.val) ∈ B then 1 else 0) := by
      ext XY
      have hS : (XY.1.val, XY.2.val) ∈ S := mem_product.mpr ⟨XY.1.property, XY.2.property⟩
      change (if interiorRejected k l J A (XY.1.val, XY.2.val) then (1 : ℝ) else 0) =
        (if (XY.1.val, XY.2.val) ∈ B then (1 : ℝ) else 0)
      simp [B, hS]
    rwa [hv]
  let I : Finset (Fin m) := univ
  let K : Finset (Fin n) := univ
  let μ := productMean I K k l f
  have hmean : μ = interiorMass k l J A := by
    unfold μ productMean interiorMass
    rw [← expect_product' (I.powersetCard k) (K.powersetCard l) (fun X Y => f X Y)]
    exact expect_indicator_eq _ _
  have hμ : μ ≤ δ := by
    rw [hmean]
    have hsub : B ⊆ D := by
      intro X hX
      exact hBD X hX X (hB hX) (by simp)
    unfold interiorMass δ density
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
  have hcentred :
      poolSquareMean I K k l (fun X Y => f X Y - μ) ≤ δ :=
    (indicator_centred_square_le_mean I K k l (fun X Y => interiorRejected k l J A (X, Y))
      (by simpa [I] using Nat.le_trans (by omega : k ≤ k + k) hkm)
      (by simpa [K] using Nat.le_trans (by omega : l ≤ l + l) hln)).trans hμ
  have hvar0 := pool_variance_from_lowEnergy I K b k l J hb
    (by simpa [I] using hm) (by simpa [K] using hn) f
  have hvar : (𝔼 U ∈ productSlice m n (b*k) (b*l),
      (poolInteriorMass k l J A U - interiorMass k l J A)^2) ≤
        C * δ ^ (1+c) / b + δ / (b : ℝ)^(J+1) := by
    have heq (U : Row m) (V : Row n) :
        poolInteriorMass k l J A (U, V) = includeBoth k l f U V := by
      unfold poolInteriorMass includeBoth WindowSlices.inclusionMean Last.Lev.realExpect
      rw [expect_product, expect_comm]
    rw [← hmean, productSlice, expect_product]
    change (𝔼 U ∈ I.powersetCard (b*k), 𝔼 V ∈ K.powersetCard (b*l),
      (poolInteriorMass k l J A (U, V) - μ)^2) ≤ _
    simp_rw [heq]
    exact hvar0.trans (add_le_add (div_le_div_of_nonneg_right hlow (by positivity))
      (div_le_div_of_nonneg_right hcentred (by positivity)))
  exact poolFailure_polynomial hb hJ hm hn hbudget A hshift C c hvar

end WindowTree
