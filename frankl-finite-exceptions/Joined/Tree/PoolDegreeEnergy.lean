module

public import Joined.Tree.PoolInclusion

@[expose] public section

open Finset Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowTree

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem level_expect_mul_zero {I : Finset α} {k i j : ℕ}
    {f g : Finset α → ℝ} (hij : i ≠ j) (hf : Last.Level I k i f)
    (hg : Last.Level I k j g) : (𝔼 X ∈ I.powersetCard k, f X * g X) = 0 := by
  have h := L_orth hij (level_mem hf) (level_mem hg)
  rw [inner_res] at h
  rw [expect_eq_sum_div_card, h, zero_div]

/-- The uniform inner product of two distinct bidegrees is zero. -/
theorem sectional_expect_mul_zero {I : Finset α} {J : Finset β} {k l : ℕ}
    {u v : ℕ × ℕ} {f g : Finset α → Finset β → ℝ}
    (huv : u ≠ v) (hf : sectionalDegree I J k l u.1 u.2 f)
    (hg : sectionalDegree I J k l v.1 v.2 g) :
    (𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, f X Y * g X Y) = 0 := by
  by_cases hi : u.1 = v.1
  · have hj : u.2 ≠ v.2 := fun h => huv (Prod.ext hi h)
    rw [expect_congr rfl (fun X hx => level_expect_mul_zero hj (hf.2 X hx) (hg.2 X hx))]
    simp [expect_eq_sum_div_card]
  · rw [expect_comm,
      expect_congr rfl (fun Y hy => level_expect_mul_zero hi (hf.1 Y hy) (hg.1 Y hy))]
    simp [expect_eq_sum_div_card]

/-- The normalized square of the sum is the sum of the normalized squares
for any finite collection of distinct bidegrees. -/
theorem bidegree_square_sum (I : Finset α) (J : Finset β) (k l : ℕ)
    (D : Finset (ℕ × ℕ)) (f : (ℕ × ℕ) → Finset α → Finset β → ℝ)
    (hf : ∀ u ∈ D, sectionalDegree I J k l u.1 u.2 (f u)) :
    poolSquareMean I J k l (fun X Y => ∑ u ∈ D, f u X Y) =
      ∑ u ∈ D, poolSquareMean I J k l (f u) := by
  have hpoint (X : Finset α) (Y : Finset β) :
      (∑ u ∈ D, f u X Y)^2 = ∑ u ∈ D, ∑ v ∈ D, f u X Y * f v X Y := by
    simp only [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
  unfold poolSquareMean
  simp_rw [hpoint, expect_sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_eq_single u]
  · simp only [pow_two]
  · intro v hv hne
    exact sectional_expect_mul_zero hne.symm (hf u hu) (hf v hv)
  · exact fun h => (h hu).elim

/-- Inclusion averaging acts on the whole decomposition with each component
weighted by the product of the two squared inclusion multipliers. -/
theorem pool_inclusion_energy_sum {I : Finset α} {J : Finset β} {k l K L : ℕ}
    (hk : k ≤ K) (hK : K ≤ I.card) (hl : l ≤ L) (hL : L ≤ J.card)
    (D : Finset (ℕ × ℕ)) (f : (ℕ × ℕ) → Finset α → Finset β → ℝ)
    (hf : ∀ u ∈ D, sectionalDegree I J k l u.1 u.2 (f u)) :
    poolSquareMean I J K L (includeBoth k l (fun X Y => ∑ u ∈ D, f u X Y)) =
      ∑ u ∈ D, inclusionWeight I.card k K u.1 * inclusionWeight J.card l L u.2 *
        poolSquareMean I J k l (f u) := by
  have hlin (U : Finset α) (V : Finset β) :
      includeBoth k l (fun X Y => ∑ u ∈ D, f u X Y) U V =
        ∑ u ∈ D, includeBoth k l (f u) U V := by
    simp only [includeBoth, WindowSlices.inclusionMean, realExpect, expect_sum_comm]
  rw [funext fun U => funext (hlin U)]
  have hincluded (u : ℕ × ℕ) (hu : u ∈ D) :
      sectionalDegree I J K L u.1 u.2 (includeBoth k l (f u)) :=
    pool_inclusion_preserves_bidegree hk hK hl hL (hf u hu)
  rw [bidegree_square_sum I J K L D _ hincluded]
  exact sum_congr rfl fun u hu => pool_inclusion_bidegree_energy hk hK hl hL (hf u hu)

/-- Low and high degrees contribute, respectively, at most the reciprocal
first-power and reciprocal (J+1)-power times their initial energies. The
constant degree has been removed by centring. -/
theorem pool_inclusion_low_high {I : Finset α} {J : Finset β} {b k l cut : ℕ}
    (hb : 0 < b) (hm : b*k ≤ I.card) (hn : b*l ≤ J.card)
    (D : Finset (ℕ × ℕ)) (f : (ℕ × ℕ) → Finset α → Finset β → ℝ)
    (hpos : ∀ u ∈ D, 0 < u.1 + u.2)
    (hf : ∀ u ∈ D, sectionalDegree I J k l u.1 u.2 (f u)) :
    poolSquareMean I J (b*k) (b*l) (includeBoth k l (fun X Y => ∑ u ∈ D, f u X Y)) ≤
      (∑ u ∈ D.filter (fun u => u.1 + u.2 ≤ cut), poolSquareMean I J k l (f u)) / b +
      (∑ u ∈ D, poolSquareMean I J k l (f u)) / (b : ℝ)^(cut + 1) := by
  have hk : k ≤ b * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ b by omega)
  have hl : l ≤ b * l := by simpa using Nat.mul_le_mul_right l (show 1 ≤ b by omega)
  have hB : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hB₀ : 0 ≤ (b : ℝ)⁻¹ := by positivity
  let E (u : ℕ × ℕ) := poolSquareMean I J k l (f u)
  have hE (u : ℕ × ℕ) : 0 ≤ E u :=
    expect_nonneg fun X _ => expect_nonneg fun Y _ => sq_nonneg (f u X Y)
  have hpow (u : ℕ × ℕ) (hu : u ∈ D) :
      ((b : ℝ)⁻¹)^(u.1 + u.2) * E u ≤
        (if u.1 + u.2 ≤ cut then (b : ℝ)⁻¹ * E u else 0) + ((b : ℝ)⁻¹)^(cut+1) * E u := by
    by_cases hsmall : u.1 + u.2 ≤ cut
    · rw [ite_eq_left hsmall]
      have h1 : ((b : ℝ)⁻¹)^(u.1 + u.2) ≤ (b : ℝ)⁻¹ := by
        simpa using pow_le_pow_of_le_one hB₀ hB (hpos u hu)
      exact (mul_le_mul_of_nonneg_right h1 (hE u)).trans
        (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hB₀ _) (hE u)))
    · rw [ite_eq_right hsmall, zero_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hB₀ hB (by omega)) (hE u)
  rw [pool_inclusion_energy_sum hk hm hl hn D f hf]
  change (∑ u ∈ D, inclusionWeight I.card k (b*k) u.1 * inclusionWeight J.card l (b*l) u.2 * E u) ≤ _
  calc
    _ ≤ ∑ u ∈ D, ((b : ℝ)⁻¹)^(u.1 + u.2) * E u :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (pool_inclusion_weight_le hb hm hn) (hE u)
    _ ≤ ∑ u ∈ D,
      ((if u.1 + u.2 ≤ cut then (b : ℝ)⁻¹ * E u else 0) + ((b : ℝ)⁻¹)^(cut+1) * E u) :=
      sum_le_sum hpow
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← mul_sum, inv_pow]
      simp only [div_eq_inv_mul, E]

end WindowTree
