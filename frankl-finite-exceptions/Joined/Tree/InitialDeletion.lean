module

public import Mathlib.Tactic
public import Joined.LastTools.Esymm
public import Joined.SliceExtension

@[expose] public section

open Finset LastTools WindowCompare
open scoped BigOperators

namespace WindowTree

variable {α : Type*} [LinearOrder α]

/-- Removing the least available inside label increases the passing
probability for a shifted rank test. A uniform extension of the
remaining k-set couples the through-label and avoiding-label laws. -/
theorem delete_minimum_slice_mean (A : Finset α) (x : α) (hx : x ∉ A)
    (k : ℕ) (hk : k ≤ A.card) (f : Finset α → ℝ)
    (hmin : ∀ y ∈ A, x < y)
    (hshift : ∀ T ⊆ A, ∀ y ∈ A \ T, x < y → f (insert x T) ≤ f (insert y T)) :
    smean (insert x A) k f ≤ smean A k f := by
  cases k with
  | zero => simp [smean]
  | succ k =>
    let a := smean A (k+1) f
    let P := A.powersetCard (k+1)
    let Q := A.powersetCard k
    have ha : smean A k (fun T => f (insert x T)) ≤ a := by
      change _ ≤ smean A (k+1) f
      rw [← smean_extend hk f]
      apply smean_mono
      intro T hT hcard
      have hne : (A \ T).Nonempty := card_pos.mp (by
        rw [card_sdiff_of_subset hT, hcard]; omega)
      rw [← expect_const hne (f (insert x T))]
      exact expect_le_expect fun y hy => hshift T hT y hy (hmin y (mem_sdiff.mp hy).1)
    have hp : (0 : ℝ) < P.card := by
      exact_mod_cast (powersetCard_nonempty.mpr hk).card_pos
    have hq : (0 : ℝ) < Q.card := by
      exact_mod_cast (powersetCard_nonempty.mpr (by omega : k ≤ A.card)).card_pos
    have hcard : (((insert x A).powersetCard (k+1)).card : ℝ) = P.card + Q.card := by
      have h := sum_split (M := A) (fun _ => (1 : ℝ)) hx k
      simpa [P,Q,nsmul_eq_mul] using h
    have hs₁ : ∑ T ∈ P, f T = a * P.card := by
      rw [show a = (∑ T ∈ P, f T) / P.card by dsimp [a, smean, P]; rw [expect_eq_sum_div_card]]
      exact (div_mul_cancel₀ _ hp.ne').symm
    have hs₂ : ∑ T ∈ Q, f (insert x T) ≤ a * Q.card := by
      have hh : smean A k (fun T => f (insert x T)) =
          (∑ T ∈ Q, f (insert x T)) / Q.card := by rw [smean, expect_eq_sum_div_card]
      rw [hh] at ha
      exact (div_le_iff₀ hq).mp ha
    rw [smean, expect_eq_sum_div_card, hcard, sum_split f hx]
    apply (div_le_iff₀ (add_pos hp hq)).mpr
    change (∑ T ∈ P, f T) + (∑ T ∈ Q, f (insert x T)) ≤ a * (P.card + Q.card)
    rw [mul_add, hs₁]
    exact add_le_add_right hs₂ _

/-- Removing a block of initial labels preserves the comparison as
long as the reduced population still supports the row size. -/
theorem delete_initial_slice_mean (A D : Finset α) (hdis : Disjoint D A)
    (k : ℕ) (hk : k ≤ A.card) (f : Finset α → ℝ)
    (hmin : ∀ x ∈ D, ∀ y ∈ A, x < y)
    (hshift : ∀ T ⊆ A ∪ D, ∀ x ∈ D, ∀ y ∈ (A ∪ D) \ T,
      x < y → f (insert x T) ≤ f (insert y T)) :
    smean (A ∪ D) k f ≤ smean A k f := by
  induction D using Finset.strongInduction with
  | H D ih =>
    by_cases hD : D.Nonempty
    · let x := D.min' hD
      let E := D.erase x
      have hx : x ∈ D := min'_mem D hD
      have he : E ⊂ D := erase_ssubset hx
      have hs : E ⊆ D := erase_subset _ _
      have hx' : x ∉ A ∪ E := fun h => (mem_union.mp h).elim
        (disjoint_left.mp hdis hx) (notMem_erase _ _)
      have hAE : A ∪ E ⊆ A ∪ D := union_subset_union (Subset.refl _) hs
      have heq : A ∪ D = insert x (A ∪ E) := by
        ext u
        simp [E]
        grind
      have h₁ : smean (A ∪ D) k f ≤ smean (A ∪ E) k f := by
        rw [heq]
        apply delete_minimum_slice_mean (A ∪ E) x hx' k
          (hk.trans (card_le_card (subset_union_left))) f
        · intro y hy
          rcases mem_union.mp hy with h | h
          · exact hmin x hx y h
          · exact lt_of_le_of_ne (min'_le _ _ (hs h)) (Ne.symm (mem_erase.mp h).1)
        · intro T hT y hy hxy
          exact hshift T (hT.trans hAE) x hx y
            (mem_sdiff.mpr ⟨hAE (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩) hxy
      refine h₁.trans (ih E he (hdis.mono_left hs)
        (fun u hu v hv => hmin u (hs hu) v hv) ?_)
      intro T hT u hu v hv hlt
      exact hshift T (hT.trans hAE) u (hs hu) v (mem_sdiff.mpr ⟨hAE (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩) hlt
    · rw [not_nonempty_iff_eq_empty.mp hD, union_empty]

end WindowTree
