module

public import Joined.InteriorTargets
public import Joined.Tree.PoolVariance

@[expose] public section

open Finset Last.Lev WindowSlices
open scoped BigOperators InnerProductSpace

namespace WindowTree

noncomputable def sliceVector {m k n l : ℕ}
    (f : Finset (Fin m) → Finset (Fin n) → ℝ) : productSliceSpace m k n l :=
  WithLp.toLp ((2 : ℕ) : ENNReal) fun X => f X.1.val X.2.val

private theorem section_mem_productDegree {m k n l i j : ℕ}
    {f : Finset (Fin m) → Finset (Fin n) → ℝ}
    (hf : sectionalDegree univ univ k l i j f) :
    sliceVector (m := m) (k := k) (n := n) (l := l) f ∈ productDegree m k n l i j := by
  constructor
  · intro Y
    exact level_mem (hf.1 Y.val Y.property)
  · intro X
    exact level_mem (hf.2 X.val X.property)

private theorem squareMean_eq_norm {m k n l : ℕ}
    (f : Finset (Fin m) → Finset (Fin n) → ℝ) :
    poolSquareMean univ univ k l f =
      ‖sliceVector (m := m) (k := k) (n := n) (l := l) f‖^2 /
        ((m.choose k : ℝ) * n.choose l) := by
  unfold poolSquareMean
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [expect_eq_sum_div_card]
  change (∑ X ∈ (univ : Finset (Fin m)).powersetCard k,
      (∑ Y ∈ (univ : Finset (Fin n)).powersetCard l, f X Y ^ 2) /
        (((univ : Finset (Fin n)).powersetCard l).card : ℝ)) /
          (((univ : Finset (Fin m)).powersetCard k).card : ℝ) =
    (∑ X : fullSlice m k, ∑ Y : fullSlice n l, f X.val Y.val ^ 2) /
      ((m.choose k : ℝ) * n.choose l)
  have h (X : fullSlice m k) :
      (∑ Y : fullSlice n l, f X.val Y.val ^ 2) = ∑ Y ∈ (univ : Finset (Fin n)).powersetCard l,
        f X.val Y ^ 2 := by
    exact sum_coe_sort ((univ : Finset (Fin n)).powersetCard l) (fun Y => f X.val Y ^ 2)
  rw [sum_congr rfl (fun X _ => h X),
    sum_coe_sort ((univ : Finset (Fin m)).powersetCard k)
      (fun X => ∑ Y ∈ (univ : Finset (Fin n)).powersetCard l, f X Y ^ 2)]
  rw [← sum_div, div_div]
  simp [card_powersetCard, mul_comm]

/-- The low positive components used in the variance split are controlled
by the degree-at-most projection from §2.10. -/
theorem lowEnergy_le_interiorProjection {m k n l cut : ℕ} (hk : cut ≤ k) (hl : cut ≤ l)
    (f : Finset (Fin m) → Finset (Fin n) → ℝ) :
    lowPositiveEnergy univ univ k l cut f ≤
      ‖(productDegreeAtMost m k n l cut).starProjection
        (sliceVector (m := m) (k := k) (n := n) (l := l) f)‖^2 /
        ((m.choose k : ℝ) * n.choose l) := by
  classical
  let F := sliceVector (m := m) (k := k) (n := n) (l := l) f
  let q (uv : ℕ × ℕ) := productLevel (univ : Finset (Fin m)) (univ : Finset (Fin n)) k l uv.1 uv.2 f
  let v (uv : ℕ × ℕ) := sliceVector (m := m) (k := k) (n := n) (l := l) (q uv)
  let D := range (k + 1) ×ˢ range (l + 1)
  let S := range (cut + 1) ×ˢ range (cut + 1)
  let W (uv : ℕ × ℕ) :=
    if uv.1 + uv.2 ≤ cut then productDegree m k n l uv.1 uv.2 else ⊥
  have hv (u : ℕ × ℕ) : v u ∈ productDegree m k n l u.1 u.2 :=
    section_mem_productDegree (productLevel_degree _ _ _ _ _ _ f)
  have hsum : (∑ uv ∈ D, v uv) = F := by
    ext X
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact productLevel_sum f X.1.property X.2.property
  have hWorth (i : ℕ × ℕ) (_ : i ∈ S) (j : ℕ × ℕ) (_ : j ∈ S)
      (hij : i ≠ j) (a : productSliceSpace m k n l) (ha : a ∈ W i)
      (b : productSliceSpace m k n l) (hb : b ∈ W j) :
      ⟪a, b⟫_ℝ = 0 := by
    by_cases hi : i.1 + i.2 ≤ cut
    · by_cases hj : j.1 + j.2 ≤ cut
      · exact product_bidegrees_orthogonal hij (by simpa [W, hi] using ha) (by simpa [W, hj] using hb)
      · have : b = 0 := by simpa [W, hj] using hb
        simp [this]
    · have : a = 0 := by simpa [W, hi] using ha
      simp [this]
  have hcomponent (u : ℕ × ℕ) (hu : u ∈ S) (hcut : u.1 + u.2 ≤ cut) :
      (W u).starProjection F = v u := by
    have huD : u ∈ D := by
      obtain ⟨h1, h2⟩ := mem_product.mp hu
      exact mem_product.mpr ⟨mem_range.mpr ((mem_range.mp h1).trans_le (Nat.succ_le_succ hk)),
        mem_range.mpr ((mem_range.mp h2).trans_le (Nat.succ_le_succ hl))⟩
    have hmem : v u ∈ W u := by simpa [W, hcut] using hv u
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    intro a ha
    rw [← hsum, inner_sub_left, sum_inner, sum_eq_single u, sub_self]
    · intro j _ hju
      exact product_bidegrees_orthogonal hju (hv j) (by simpa [W, hcut] using ha)
    · exact fun h => (h huD).elim
  have hsub : (positiveLevels k l).filter (fun uv => uv.1 + uv.2 ≤ cut) ⊆ S := by
    intro uv huv
    have hcut := (mem_filter.mp huv).2
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  have hbound :
      (∑ uv ∈ (positiveLevels k l).filter (fun uv => uv.1 + uv.2 ≤ cut), ‖v uv‖^2) ≤
        ‖(productDegreeAtMost m k n l cut).starProjection F‖^2 := by
    change _ ≤ ‖(S.sup W).starProjection F‖^2
    rw [orthogonal_projection_join_energy S W hWorth]
    refine (le_of_eq (sum_congr rfl fun u hu => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    rw [hcomponent u (hsub hu) (mem_filter.mp hu).2]
  unfold lowPositiveEnergy
  have hnorm (u : ℕ × ℕ) : poolSquareMean univ univ k l (q u) =
      ‖v u‖^2 / ((m.choose k : ℝ) * n.choose l) := squareMean_eq_norm (q u)
  rw [sum_congr rfl (fun u _ => hnorm u), ← sum_div]
  exact div_le_div_of_nonneg_right hbound (by positivity)

end WindowTree
