module

public import Joined.OrderedCorrelation
public import Joined.Tree.PoolRows
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset Window WindowSlices
open scoped BigOperators

namespace WindowTree

/-- Right shifts generate the componentwise order on sorted rows. -/
theorem sorted_monotone_of_rightShift {n k : ℕ} (f : Row n → ℝ)
    (hf : ∀ X ∈ slice n k, ∀ x ∈ X, ∀ y ∉ X, x < y → f X ≤ f (rightShift X x y))
    {A B : Slice n k} (hAB : SortedLE A B) : f A.val ≤ f B.val := by
  classical
  let a := (sortSample n k A).val
  let b := (sortSample n k B).val
  have ha : StrictMono a := (sortSample n k A).property
  have hb : StrictMono b := (sortSample n k B).property
  have hab (j : Fin k) : a j ≤ b j := hAB j
  let mix (t : ℕ) (j : Fin k) := if t ≤ j.val then b j else a j
  have hmix (t : ℕ) : StrictMono (mix t) := by
    intro i j hij
    have hval : i.val < j.val := hij
    by_cases hj : t ≤ j.val
    · by_cases hi : t ≤ i.val
      · simpa [mix, hi, hj] using hb hij
      · simpa [mix, hi, hj] using (hab i).trans_lt (hb hij)
    · have hi : ¬ t ≤ i.val := by omega
      simpa [mix, hi, hj] using ha hij
  let R (t : ℕ) : Row n := univ.image (mix t)
  have hR (t : ℕ) : R t ∈ slice n k :=
    mem_powersetCard.mpr ⟨subset_univ _, by simp [R, card_image_of_injective _ (hmix t).injective]⟩
  have hends : R k = A.val ∧ R 0 = B.val := by
    constructor
    · have hm : mix k = a := by
        funext j
        simp [mix, not_le_of_gt j.isLt]
      simp only [R, hm]
      exact congrArg Subtype.val ((sortSample n k).symm_apply_apply A)
    · have hm : mix 0 = b := by
        funext j
        simp [mix]
      simp only [R, hm]
      exact congrArg Subtype.val ((sortSample n k).symm_apply_apply B)
  have step (t : ℕ) : f (R (t + 1)) ≤ f (R t) := by
    by_cases ht : t < k
    · let u : Fin k := ⟨t, ht⟩
      have hm₁ : mix (t + 1) u = a u := by simp [mix, u]
      have hm₂ : mix t u = b u := by simp [mix, u]
      have hother (j : Fin k) (hj : j ≠ u) : mix (t + 1) j = mix t j := by
        have hjval : j.val ≠ t := fun h => hj (Fin.ext h)
        have he : t + 1 ≤ j.val ↔ t ≤ j.val := by omega
        simp [mix, he]
      rcases (hab u).eq_or_lt with he | hl
      · have hm : mix (t + 1) = mix t := by
          funext j
          by_cases hj : j = u
          · rw [hj, hm₁, hm₂, he]
          · exact hother j hj
        simp [R, hm]
      · have hx : a u ∈ R (t + 1) := mem_image.mpr ⟨u, mem_univ _, hm₁⟩
        have hy : b u ∉ R (t + 1) := by
          intro hy
          obtain ⟨j, _, hj⟩ := mem_image.mp hy
          by_cases hju : j = u
          · rw [hju, hm₁] at hj
            exact hl.ne hj
          · rw [hother j hju, ← hm₂] at hj
            exact hju ((hmix t).injective hj)
        have hnew : rightShift (R (t + 1)) (a u) (b u) = R t := by
          ext z
          simp only [rightShift, R, mem_insert, mem_erase, mem_image, mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨hza, j, rfl⟩)
            · exact ⟨u, hm₂⟩
            · have hju : j ≠ u := by
                intro h
                subst j
                exact hza hm₁
              exact ⟨j, (hother j hju).symm⟩
          · rintro ⟨j, rfl⟩
            by_cases hju : j = u
            · left
              rw [hju, hm₂]
            · right
              rw [← hother j hju]
              exact ⟨fun he => hju ((hmix (t + 1)).injective (he.trans hm₁.symm)), j, rfl⟩
        exact (hf _ (hR _) _ hx _ hy hl).trans_eq (congrArg f hnew)
    · have hm : mix (t + 1) = mix t := by
        funext j
        have h₁ : ¬ t + 1 ≤ j.val := by have := j.isLt; omega
        have h₂ : ¬ t ≤ j.val := by have := j.isLt; omega
        simp [mix, h₁, h₂]
      simp [R, hm]
  have hh := (antitone_nat_of_succ_le (f := fun t => f (R t)) step) (Nat.zero_le k)
  change f (R k) ≤ f (R 0) at hh
  rwa [hends.1, hends.2] at hh

end WindowTree
