module

public import Joined.InteriorProjectionFinish

@[expose] public section

open Finset Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowSlices

private theorem mean_indicator_subtype {Ω : Type*} [DecidableEq Ω]
    (s A : Finset Ω) (h : A ⊆ s) :
    (𝔼 x : s, if x.val ∈ A then (1:ℝ) else 0) = (A.card : ℝ)/s.card := by
  calc
    _ = 𝔼 x ∈ s, if x ∈ A then (1:ℝ) else 0 :=
      expect_subtype_finset s (fun x => if x ∈ A then 1 else 0)
    _ = _ := by
      rw [expect_eq_sum_div_card,sum_boole]
      have he : s.filter (· ∈ A) = A := by
        ext x
        exact mem_filter.trans ⟨And.right, fun hx => ⟨h hx,hx⟩⟩
      rw [he]

private theorem slice_density {m k : ℕ} (A : Finset (Finset (Fin m)))
    (h : A ⊆ Window.slice m k) :
    (𝔼 x : fullSlice m k, if x.val ∈ A then (1:ℝ) else 0) = (A.card : ℝ)/m.choose k := by
  calc
    _ = (A.card : ℝ)/(Window.slice m k).card := mean_indicator_subtype _ _ h
    _ = _ := by rw [Window.slice,card_powersetCard,card_univ,Fintype.card_fin]

private theorem product_density {m k n l : ℕ} (A : Finset (Finset (Fin m) × Finset (Fin n)))
    (h : A ⊆ (Window.slice m k).product (Window.slice n l)) :
    (𝔼 x : fullSlice m k × fullSlice n l, if (x.1.val,x.2.val) ∈ A then (1:ℝ) else 0) =
      (A.card : ℝ)/((m.choose k : ℝ)*n.choose l) := by
  let s := Window.slice m k
  let t := Window.slice n l
  calc
    _ = 𝔼 x : s ×ˢ t, if x.val ∈ A then (1:ℝ) else 0 :=
      Fintype.expect_equiv (Equiv.Finset.prod s t).symm _ _ (fun _ => rfl)
    _ = (A.card : ℝ)/(s ×ˢ t).card := mean_indicator_subtype _ _ h
    _ = _ := by
      rw [card_product,Nat.cast_mul]
      simp [s,t,Window.slice,card_powersetCard]

private theorem slice_degree_join {m k j : ℕ} :
    (range (j+1)).sup (L (univ : Finset (Fin m)) k) = V univ k (j+1) := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro i hi g hg
    exact V_mono (by have := mem_range.mp hi; omega) hg.1
  · intro g hg
    have he : (∑ i ∈ range (j+1), pr (univ : Finset (Fin m)) k i g) = g := by
      simp only [pr_apply]
      rw [sum_range_sub fun i => (V (univ : Finset (Fin m)) k i).starProjection g,
        V_zero,Submodule.starProjection_eq_self_iff.mpr hg]
      simp
    rw [← he]
    exact Submodule.sum_mem _ fun i hi =>
      (le_sup hi : L (univ : Finset (Fin m)) k i ≤
        (range (j+1)).sup (L (univ : Finset (Fin m)) k)) (pr_mem _)

/-- The full projection target of §2.10 on a slice. -/
theorem interior_projection_target : ∀ j : ℕ, 0 < j →
    ∃ (C c : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧
      ∀ m k : ℕ, k₀ ≤ k → k+k ≤ m →
      ∀ (A D : Finset (Finset (Fin m))),
      D ⊆ Window.slice m k → A ⊆ sliceInterior (univ : Finset (Fin m)) k j D →
      let δ := (D.card : ℝ) / m.choose k
      let f := interiorFamilyIndicator A
      ‖(V (univ : Finset (Fin m)) k (j+1)).starProjection
        (res (univ : Finset (Fin m)) k f)‖^2 / m.choose k ≤ C * δ^(1+c) := by
  classical
  intro j _hj
  refine ⟨(j+1 : ℕ) * degreeBudget j, InteriorBlock.tensorExponent j,
    20*j, by have := degree_budget_pos j; positivity, InteriorBlock.tensorExponent_pos j, ?_⟩
  intro m k hk hhalf A D hD hA
  dsimp only
  let δ := (D.card : ℝ) / m.choose k
  let F := res (univ : Finset (Fin m)) k (interiorFamilyIndicator A)
  let H := L (univ : Finset (Fin m)) k
  have hhk : k ≤ m := by omega
  letI : Nonempty (fullSlice m k) := (powersetCard_nonempty.mpr (by simpa using hhk)).coe_sort
  have hd : (𝔼 x : fullSlice m k, if x.val ∈ D then (1:ℝ) else 0) = δ :=
    slice_density D hD
  have hδ : 0 ≤ δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [← hd]
    exact (expect_le_expect (g := fun _ => 1) (fun _ _ => by split_ifs <;> norm_num)).trans_eq
      (Fintype.expect_const _)
  have hball (x y : fullSlice m k) (hx : x.val ∈ A)
      (hxy : (x.val \ y.val).card ≤ j) : y.val ∈ D := by
    have h := hA hx
    simp only [sliceInterior,mem_filter] at h
    exact h.2 _ y.property hxy
  have hmass : (𝔼 x : fullSlice m k, if x.val ∈ A then (1:ℝ) else 0) ≤ δ := by
    rw [← hd]
    exact expect_le_expect fun x _ => by
      by_cases hx : x.val ∈ A
      · simp [hx,hball x x hx (by simp)]
      · rw [ite_eq_right hx]
        split_ifs <;> norm_num
  have hproj (i : ℕ) (hi : i ≤ j) :
      ‖(H i).starProjection F‖^2 / (m.choose k : ℝ) ≤
        degreeBudget j * δ^(1 + InteriorBlock.tensorExponent j) := by
    have hE (g : SliceSpace m k) (hg : g ∈ H i) :
        (𝔼 x : fullSlice m k, if x.val ∈ A then (g x)^2 else 0) ≤
          (degreeBudget j * δ^(InteriorBlock.tensorExponent j)) * 𝔼 x, (g x)^2 := by
      let B := InteriorBlock.sliceDegree m k i
      let D' (x : fullSlice m k) := x.val ∈ D
      have he := InteriorBlock.sliceDegree_hasEstimate (m := m) (b := i)
        (by omega : 20*i ≤ k) hhalf D' (fun x => g x) hg
      have hdB : B.mass D' = δ := by
        unfold InteriorBlock.mass
        refine (expect_congr rfl fun x _ => ?_).trans hd
        by_cases hx : x.val ∈ D <;> simp [D',hx]
      change B.energy D' (fun x => g x) ≤
        sliceEnergyConst i * (B.mass D')^(InteriorBlock.tensorExponent i) *
          𝔼 x : fullSlice m k, (g x)^2 at he
      rw [hdB] at he
      refine (expect_le_expect (g := fun x => if B.inside D' x then (g x)^2 else 0)
        (fun x _ => ?_)).trans (he.trans ?_)
      · by_cases hx : x.val ∈ A
        · have hx' : B.inside D' x := by
            intro y hy hxy
            change (x.val \ y.val).card ≤ i at hxy
            exact hball x y hx (hxy.trans hi)
          rw [ite_eq_left hx,ite_eq_left hx']
        · rw [ite_eq_right hx]
          split_ifs <;> first | exact sq_nonneg _ | exact le_rfl
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul (degree_budget_bound hi)
            (Real.rpow_le_rpow_of_exponent_ge' hδ hδ₁ (InteriorBlock.tensorExponent_pos j).le
              (tensorExponent_antitone hi))
            (Real.rpow_nonneg hδ _) (degree_budget_pos j).le)
          (expect_nonneg fun x _ => sq_nonneg _)
    have h := projection_from_restricted_energy (H i) (fun x => x.val ∈ A) hδ
      (mul_nonneg (degree_budget_pos j).le (Real.rpow_nonneg hδ _)) hmass hE
    rw [card_fullSlice] at h
    refine h.trans_eq ?_
    rw [Real.rpow_add_of_nonneg hδ (by norm_num) (InteriorBlock.tensorExponent_pos j).le,
      Real.rpow_one]
    ring
  change ‖(V univ k (j+1)).starProjection F‖^2 / (m.choose k : ℝ) ≤ _
  rw [← slice_degree_join (m := m),orthogonal_projection_join_energy (range (j+1)) H
      (fun i _ t _ hne _ hg _ hv => L_orth hne hg hv) F,sum_div]
  exact (sum_le_sum (fun i hi => hproj i (by have := mem_range.mp hi; omega))).trans_eq (by
    rw [sum_const,card_range,nsmul_eq_mul]; ring)

/-- The total-degree projection subspace on a product of two slices. -/
def productDegreeAtMost (m k n l j : ℕ) : Submodule ℝ (productSliceSpace m k n l) :=
  ((range (j+1)).product (range (j+1))).sup (fun ab =>
    if ab.1 + ab.2 ≤ j then productDegree m k n l ab.1 ab.2 else ⊥)

/-- The full projection target of §2.10 on a product of two slices. -/
theorem interior_projection_product_target : ∀ j : ℕ, 0 < j →
    ∃ (C c : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧
      ∀ m k n l : ℕ, k₀ ≤ k → k₀ ≤ l → k+k ≤ m → l+l ≤ n →
      ∀ (A D : Finset (Finset (Fin m) × Finset (Fin n))),
      A ⊆ (Window.slice m k).product (Window.slice n l) →
      D ⊆ (Window.slice m k).product (Window.slice n l) →
      (∀ XY ∈ A, ∀ UV ∈ (Window.slice m k).product (Window.slice n l),
        (XY.1 \ UV.1).card + (XY.2 \ UV.2).card ≤ j → UV ∈ D) →
      let N := ((m.choose k : ℝ) * n.choose l)
      let δ := (D.card : ℝ) / N
      let f : productSliceSpace m k n l := WithLp.toLp ((2 : ℕ) : ENNReal)
        (fun XY => if (XY.1.val,XY.2.val) ∈ A then 1 else 0)
      ‖(productDegreeAtMost m k n l j).starProjection f‖^2 / N ≤ C * δ^(1+c) := by
  classical
  intro j _hj
  let C : ℝ := 2 * degreeBudget j
  let c : ℝ := InteriorBlock.tensorExponent j / 2
  have hC : 0 < C := mul_pos (by norm_num) (degree_budget_pos j)
  have hc : 0 < c := div_pos (InteriorBlock.tensorExponent_pos j) (by norm_num)
  refine ⟨(j+1 : ℕ)^2 * C,c,20*j,by positivity,hc,?_⟩
  intro m k n l hk hl hkm hln A D _hA hD hAD
  dsimp only
  let Ω := fullSlice m k × fullSlice n l
  let A' (x : Ω) := (x.1.val,x.2.val) ∈ A
  let D' (x : Ω) := (x.1.val,x.2.val) ∈ D
  let N : ℝ := (m.choose k : ℝ) * n.choose l
  let δ : ℝ := D.card / N
  let F : productSliceSpace m k n l := WithLp.toLp 2 (fun x => if A' x then 1 else 0)
  let T := (range (j+1)).product (range (j+1))
  let H (a : ℕ × ℕ) := if a.1+a.2 ≤ j then productDegree m k n l a.1 a.2 else ⊥
  have hδ : 0 ≤ δ := by unfold δ N; positivity
  have hd : (𝔼 x : Ω, if D' x then (1:ℝ) else 0) = δ := product_density D hD
  have htrans (x y : Ω) (hx : A' x) (hdist : (x.1.val \ y.1.val).card +
      (x.2.val \ y.2.val).card ≤ j) : D' y :=
    hAD _ hx _ (mem_product.mpr ⟨y.1.property,y.2.property⟩) hdist
  have hm : (𝔼 x : Ω, if A' x then (1:ℝ) else 0) ≤ δ := by
    rw [← hd]
    exact expect_le_expect fun x _ => by
      by_cases hx : A' x
      · simp [hx,htrans x x hx (by simp)]
      · rw [ite_eq_right hx]
        split_ifs <;> norm_num
  have ho : ∀ i ∈ T, ∀ t ∈ T, i ≠ t → ∀ u ∈ H i, ∀ v ∈ H t, ⟪u,v⟫_ℝ = 0 := by
    intro i hi t ht hne u hu v hv
    by_cases hi' : i.1+i.2 ≤ j
    · by_cases ht' : t.1+t.2 ≤ j
      · exact product_bidegrees_orthogonal hne (by simpa [H,hi'] using hu) (by simpa [H,ht'] using hv)
      · rw [show v = 0 by simpa [H,ht'] using hv,inner_zero_right]
    · rw [show u = 0 by simpa [H,hi'] using hu,inner_zero_left]
  have hN : (Fintype.card Ω : ℝ) = N := by simp [Ω,N,Fintype.card_prod]
  have hbound (i : ℕ × ℕ) (_hi : i ∈ T) :
      ‖(H i).starProjection F‖^2 / N ≤ C * δ^(1+c) := by
    have hE (g : productSliceSpace m k n l) (hg : g ∈ H i) :
        (𝔼 x, if A' x then (g x)^2 else 0) ≤ (C * δ^c) * 𝔼 x, (g x)^2 := by
      by_cases h : i.1+i.2 ≤ j
      · have hv : g ∈ productDegree m k n l i.1 i.2 := by simpa [H,h] using hg
        have he := product_bidegree_restricted_energy hk hl hkm hln h A' D' htrans g hv
        rwa [hd] at he
      · have hz : g = 0 := by simpa [H,h] using hg
        simp [hz]
    have he := projection_from_restricted_energy (H i) A' hδ
      (mul_nonneg hC.le (Real.rpow_nonneg hδ _)) hm hE
    rw [hN] at he
    refine he.trans_eq ?_
    rw [Real.rpow_add_of_nonneg hδ (by norm_num) hc.le,Real.rpow_one]
    ring
  change ‖(T.sup H).starProjection F‖^2 / N ≤ _
  rw [orthogonal_projection_join_energy T H ho,sum_div]
  have hcard : T.card = (j+1)^2 := by
    simp [T,Finset.card_product,pow_two]
  refine (sum_le_sum hbound).trans_eq ?_
  change (∑ _i ∈ T, C * δ^(1+c)) = _ * δ^(1+c)
  rw [sum_const,nsmul_eq_mul,hcard,Nat.cast_pow]
  ring

end WindowSlices
