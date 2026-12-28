module

public import Mathlib.Data.Fintype.Perm
public import Joined.LastTools.SteinPair
public import Joined.PermutationMoments

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Score of a permutation with position weights (a) and label weights (b). -/
noncomputable def permutationScore (a b : ι → ℝ) (π : Equiv.Perm ι) : ℝ :=
  ∑ i, a i * b (π i)

/-- The space of a permutation and two independent positions to exchange. -/
abbrev PermutationStep (ι : Type*) := Equiv.Perm ι × ι × ι

/-- The permutation after exchanging the two marked positions. -/
def transposePositions (T : PermutationStep ι) : Equiv.Perm ι :=
  (Equiv.swap T.2.1 T.2.2).trans T.1

theorem permutation_score_step (a b : ι → ℝ) (T : PermutationStep ι) :
    permutationScore a b T.1 - permutationScore a b (transposePositions T) =
      (a T.2.1 - a T.2.2) * (b (T.1 T.2.1) - b (T.1 T.2.2)) := by
  rcases T with ⟨π, i, j⟩
  by_cases h : i = j
  · subst j
    simp [transposePositions]
  have hi : i ∈ (univ : Finset ι).erase j := by simp [h]
  have hj : j ∈ (univ : Finset ι) := mem_univ _
  let f (x : ι) := a x * b (π x)
  let g (x : ι) := a x * b (π (Equiv.swap i j x))
  have hf : ∑ x, f x = (∑ x ∈ (univ.erase j).erase i, f x) + f i + f j := by
    rw [sum_erase_add _ f hi, sum_erase_add _ f hj]
  have hg : ∑ x, g x = (∑ x ∈ (univ.erase j).erase i, g x) + g i + g j := by
    rw [sum_erase_add _ g hi, sum_erase_add _ g hj]
  have he : (∑ x ∈ (univ.erase j).erase i, f x) =
      ∑ x ∈ (univ.erase j).erase i, g x := by
    apply sum_congr rfl
    intro x hx
    rw [mem_erase, mem_erase] at hx
    simp only [f, g, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1]
  change (∑ x, f x) - (∑ x, g x) = _
  rw [hf, hg, he]
  simp only [f, g, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Unnormalized conditional variance for the permutation exchange. -/
noncomputable def permutationVariation (a b : ι → ℝ) (π : Equiv.Perm ι) : ℝ :=
  (∑ i, a i ^ 2 * b (π i) ^ 2) / 2 +
    (∑ i, a i ^ 2) * (∑ i, b i ^ 2) / (2 * Fintype.card ι) +
    permutationScore a b π ^ 2 / Fintype.card ι

private def reverseStepFun (T : PermutationStep ι) : PermutationStep ι :=
  (transposePositions T, T.2)

omit [Fintype ι] in
private theorem reverse_step_involutive :
    Function.Involutive (reverseStepFun (ι := ι)) := by
  rintro ⟨π, i, j⟩
  change (transposePositions (transposePositions (π, i, j), i, j), (i, j)) = (π, i, j)
  congr 1
  ext x
  change π (Equiv.swap i j (Equiv.swap i j x)) = π x
  rw [Equiv.swap_apply_self]

private def reverseStep : Equiv.Perm (PermutationStep ι) :=
  reverse_step_involutive.toPerm reverseStepFun

private theorem reverse_step_fst (T : PermutationStep ι) :
    (reverseStep T).1 = transposePositions T := rfl

private theorem transpose_reverse_step (T : PermutationStep ι) :
    transposePositions (reverseStep T) = T.1 :=
  congrArg Prod.fst (reverse_step_involutive T)

private theorem sum_permutation_step (f : PermutationStep ι → ℝ) :
    (∑ T, f T) = ∑ π, ∑ i, ∑ j, f (π, i, j) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl (fun π _ => Fintype.sum_prod_type (fun p => f (π, p)))

noncomputable def permutationStepWeight (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ :=
  (Fintype.card (PermutationStep ι) : ℝ)⁻¹

theorem permutation_step_mean [Nonempty ι] (f : Equiv.Perm ι → ℝ) :
    (∑ T : PermutationStep ι, permutationStepWeight ι * f T.1) =
      (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ π, f π := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hp : (Fintype.card (Equiv.Perm ι) : ℝ) ≠ 0 := by positivity
  rw [sum_permutation_step, mul_sum]
  apply sum_congr rfl
  intro π _
  simp only [sum_const, card_univ, nsmul_eq_mul, permutationStepWeight,
    Fintype.card_prod, Nat.cast_mul]
  field_simp

theorem permutation_exchange_pair [Nonempty ι] (a b : ι → ℝ)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (s : ℝ) (hs : 0 < s) :
    LastTools.ExPair (univ : Finset (PermutationStep ι))
      (fun _ => permutationStepWeight ι)
      (fun T => permutationScore a b T.1 / s)
      (fun T => permutationScore a b (transposePositions T) / s)
      (fun T => permutationVariation a b T.1 / s ^ 2)
      (2 / Fintype.card ι) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  refine ⟨fun _ _ => by unfold permutationStepWeight; positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · simp only [permutationStepWeight, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  · intro F
    simpa only [reverse_step_fst, transpose_reverse_step] using (Equiv.sum_comp (reverseStep (ι := ι)) (fun T =>
      permutationStepWeight ι * F (permutationScore a b T.1 / s)
        (permutationScore a b (transposePositions T) / s))).symm
  · intro h
    rw [sum_permutation_step, mul_sum, sum_permutation_step]
    apply sum_congr rfl
    intro π _
    have hbp : (∑ i, b (π i)) = 0 := (Equiv.sum_comp π b).trans hb
    let w := permutationStepWeight ι
    let H := h (permutationScore a b π / s)
    have he (i j : ι) :
        w * ((permutationScore a b π / s -
          permutationScore a b (transposePositions (π, i, j)) / s) * H) =
        (w * H / s) * ((a i - a j) * (b (π i) - b (π j))) := by
      rw [← sub_div, permutation_score_step a b (π, i, j)]
      ring
    change (∑ i : ι, ∑ j : ι, w * ((permutationScore a b π / s -
        permutationScore a b (transposePositions (π, i, j)) / s) * H)) =
      ∑ i : ι, ∑ j : ι, (2 / Fintype.card ι) * (w * ((permutationScore a b π / s) * H))
    simp only [he, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [permutation_exchange_drift a (fun i => b (π i)) ha hbp]
    unfold permutationScore
    field_simp
  · intro h
    rw [sum_permutation_step, mul_sum, sum_permutation_step]
    apply sum_congr rfl
    intro π _
    have hbp : (∑ i, b (π i)) = 0 := (Equiv.sum_comp π b).trans hb
    let w := permutationStepWeight ι
    let H := h (permutationScore a b π / s)
    have he (i j : ι) :
        w * ((permutationScore a b π / s -
          permutationScore a b (transposePositions (π, i, j)) / s) ^ 2 * H) =
        (w * H / s ^ 2) * ((a i - a j)^2 * (b (π i) - b (π j))^2) := by
      rw [← sub_div, permutation_score_step a b (π, i, j)]
      ring
    change (∑ i : ι, ∑ j : ι, w * ((permutationScore a b π / s -
        permutationScore a b (transposePositions (π, i, j)) / s) ^ 2 * H)) =
      ∑ i : ι, ∑ j : ι, (2 * (2 / Fintype.card ι)) * (w * ((permutationVariation a b π / s ^ 2) * H))
    simp only [he, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [permutation_exchange_quadratic a (fun i => b (π i)) ha hbp,
      Equiv.sum_comp π (fun i => b i ^ 2)]
    unfold permutationVariation permutationScore
    field_simp
    <;> ring

end WindowCompare
