module

public import Joined.LinearPart
public import Joined.Tree.CurvatureLabelConditionalLaws

@[expose] public section

open Finset LastTools WindowSlices
open scoped BigOperators

namespace WindowTree

/-- A bounded input to the degree-one slice projection has bounded
coefficients, uniformly in the sampling fraction. -/
theorem curvature_slice_coefficient_bound {α : Type*} [DecidableEq α] {A : Finset α}
    {k : ℕ} (hk : 0 < k) (hA : k < A.card) {y : α} (hy : y ∈ A)
    (f : Finset α → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ X ∈ A.powersetCard k, |f X| ≤ M) :
    |bitCoeff A k f y| ≤ 2*M := by
  unfold bitCoeff bitDifference
  dsimp only
  rw [curvature_present_label_mean A k hk hA.le y hy,curvature_absent_label_mean A k hA y hy]
  have hmean {d : ℕ} (F : Finset α → ℝ) (hF : ∀ X ∈ (A.erase y).powersetCard d, |F X| ≤ M) :
      |smean (A.erase y) d F| ≤ M := by
    change |𝔼 X ∈ (A.erase y).powersetCard d, F X| ≤ M
    by_cases hN : ((A.erase y).powersetCard d).Nonempty
    · exact (abs_expect_le ..).trans (by rw [← expect_const hN M]; exact expect_le_expect hF)
    · simpa [not_nonempty_iff_eq_empty.mp hN] using hM
  have hs : |smean (A.erase y) (k-1) (fun X => f (insert y X))| ≤ M := by
    refine hmean _ (fun X hX => hf _ ?_)
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hX
    have hn : y ∉ X := fun h => notMem_erase _ _ (hsub h)
    exact mem_powersetCard.mpr ⟨insert_subset hy (hsub.trans (erase_subset ..)),
      by rw [card_insert_of_notMem hn,hcard]; omega⟩
  have ht : |smean (A.erase y) k f| ≤ M :=
    hmean _ fun X hX => hf X (mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp hX).1.trans (erase_subset ..),(mem_powersetCard.mp hX).2⟩)
  have hc : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card by omega)
  have hC : 0 ≤ 1-1/(A.card : ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hc)
  rw [abs_mul,abs_of_nonneg hC]
  refine (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity))).trans ?_
  exact (abs_sub ..).trans (by linarith)

end WindowTree
