module

public import Joined.FieldDeletionStep
public import Joined.SliceSwapNorm

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem swap_row_of_mem_notMem {n : ℕ} (X : Row n) {x y : Fin n}
    (hx : x ∈ X) (hy : y ∉ X) :
    X.map (Equiv.swap x y).toEmbedding = rightShift X x y := by
  have hne : x ≠ y := fun h => hy (h ▸ hx)
  ext z
  simp only [mem_map_equiv,Equiv.symm_swap,rightShift,mem_insert,mem_erase]
  by_cases hzx : z = x
  · subst z
    simp [Equiv.swap_apply_left,hy,hne]
  · by_cases hzy : z = y
    · subst z
      simp [Equiv.swap_apply_right,hx]
    · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy,hzx,hzy]

private theorem swap_row_if_same_membership {n : ℕ} (X : Row n) (x y : Fin n)
    (hxy : x ∈ X ↔ y ∈ X) :
    X.map (Equiv.swap x y).toEmbedding = X := by
  ext z
  simp only [mem_map_equiv,Equiv.symm_swap]
  by_cases hzx : z = x
  · subst z
    rw [Equiv.swap_apply_left]
    exact hxy.symm
  · by_cases hzy : z = y
    · subst z
      rw [Equiv.swap_apply_right]
      exact hxy
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

/-- Each selected-to-unused exchange contributes twice in the
ordered transposition sum. The remaining transpositions fix the row. -/
theorem field_swap_increment_sum {n : ℕ} (g : Row n → ℝ) (X : Row n)
    (F : ℝ → ℝ) (hF : F 0 = 0) :
    (∑ p : DistinctLabelPair n, F (g (X.map (Equiv.swap p.val.1 p.val.2).toEmbedding)-g X)) =
      2*∑ x ∈ X, ∑ y ∈ Xᶜ, F (g (rightShift X x y)-g X) := by
  classical
  let J (x y : Fin n) := F (g (X.map (Equiv.swap x y).toEmbedding)-g X)
  have hj (x y : Fin n) : J x y = J y x := by simp only [J,Equiv.swap_comm x y]
  have hSame (x y : Fin n) (he : x ∈ X ↔ y ∈ X) : J x y = 0 := by
    simp only [J,swap_row_if_same_membership X x y he,sub_self,hF]
  have hMove (x y : Fin n) (hx : x ∈ X) (hy : y ∈ Xᶜ) :
      J x y = F (g (rightShift X x y)-g X) := by
    dsimp only [J]
    rw [swap_row_of_mem_notMem X hx (mem_compl.mp hy)]
  have hSub : (∑ p : DistinctLabelPair n, J p.val.1 p.val.2) =
      ∑ x : Fin n, ∑ y : Fin n, J x y := by
    have he : (univ : Finset (DistinctLabelPair n)) =
        (univ : Finset (Fin n × Fin n)).subtype (fun p => p.1 ≠ p.2) := by ext p; simp
    let F : Fin n × Fin n → ℝ := fun p => J p.1 p.2
    change (∑ p : DistinctLabelPair n, F p.val) = _
    rw [he, Finset.sum_subtype_eq_sum_filter, ← Finset.sum_product univ univ F,
      univ_product_univ]
    apply sum_subset (filter_subset _ _) fun p _ hp => ?_
    have he : p.1 = p.2 := by simpa using hp
    exact hSame p.1 p.2 (he ▸ Iff.rfl)
  change (∑ p : DistinctLabelPair n, J p.val.1 p.val.2) = _
  rw [hSub]
  have split (k : Fin n → ℝ) : (∑ x, k x) = (∑ x ∈ X, k x)+(∑ x ∈ Xᶜ,k x) := by
    rw [← sum_union disjoint_compl_right,union_compl]
  have hLeft (x : Fin n) (hx : x ∈ X) : (∑ y, J x y) = ∑ y ∈ Xᶜ,J x y := by
    rw [split, sum_eq_zero (fun y hy => hSame x y (iff_of_true hx hy)),zero_add]
  have hRight (x : Fin n) (hx : x ∈ Xᶜ) : (∑ y, J x y) = ∑ y ∈ X,J x y := by
    rw [split, sum_eq_zero (fun y hy => hSame x y (iff_of_false (mem_compl.mp hx) (mem_compl.mp hy))), add_zero]
  rw [split, sum_congr rfl hLeft, sum_congr rfl hRight, sum_comm (s := Xᶜ)]
  have hSwap : (∑ x ∈ X, ∑ y ∈ Xᶜ, J y x) = ∑ x ∈ X, ∑ y ∈ Xᶜ, J x y :=
    sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => hj y x))
  rw [hSwap, ← two_mul]
  exact congrArg (fun z : ℝ => 2*z) (sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => hMove x y hx hy)))

/-- The exact deletion drift is the negative transposition
Laplacian, with the conversion from ordered pairs to reextensions. -/
theorem field_deletion_laplacian {n : ℕ} (g : Row n → ℝ) (X : Row n) :
    (𝔼 x ∈ X, ((𝔼 y ∈ (X.erase x)ᶜ, g (insert y (X.erase x)))-g X)) =
      -(∑ p : DistinctLabelPair n, (g X-g (X.map (Equiv.swap p.val.1 p.val.2).toEmbedding))) /
        (2*(X.card : ℝ)*((Xᶜ.card : ℝ)+1)) := by
  rw [field_deletion_drift, ← sum_neg_distrib]
  simp only [neg_sub]
  have H := field_swap_increment_sum g X id rfl
  simp only [id_eq] at H
  rw [H]
  rw [mul_assoc,mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The deletion second moment is controlled by the transposition
square increment, with the same exact normalization. -/
theorem field_deletion_gamma {n : ℕ} (g : Row n → ℝ) (X : Row n) :
    (𝔼 x ∈ X, ((𝔼 y ∈ (X.erase x)ᶜ, g (insert y (X.erase x)))-g X)^2) ≤
      (∑ p : DistinctLabelPair n, (g (X.map (Equiv.swap p.val.1 p.val.2).toEmbedding)-g X)^2) /
        (2*(X.card : ℝ)*((Xᶜ.card : ℝ)+1)) := by
  refine (field_deletion_second_moment g X).trans_eq ?_
  rw [field_swap_increment_sum g X (fun x => x^2) (by norm_num)]
  rw [mul_assoc,mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

end WindowRanks
