module

public import TreeSwitchZero.PairedSpace

@[expose] public section


/-! A single nonzero assigned entry permits the first exchange in
every ordering without any parameter denominator. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Substitution Submodule
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (A : Paired I) (ha : ∀ i b, A i (i,b) ≠ 0)
include ha

theorem first_space (j : Col I) : (ratio A j)⁻¹ ∈ space A := by
  let T := univ.erase j
  let B : Finset (Label I) := T.disjSum {j.1}
  let W := span ℝ (arrangement A '' (B : Set (Label I)))
  have hx (i : Col I) (hi : i ≠ j) : X i ∈ W :=
    subset_span ⟨Sum.inl i, by simp [B,T,hi], rfl⟩
  have hr : row A j.1 ∈ W := subset_span ⟨Sum.inr j.1, by simp [B],rfl⟩
  have hw : Lin (Col I) ℝ ≤ W := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i = j
    · subst i
      change (X j : Pol (Col I)) ∈ W
      have rest : (∑ k ∈ T, algebraMap ℝ (Pol (Col I)) (A j.1 k) * X k) ∈ W := by
        refine Submodule.sum_mem _ fun k hk => ?_
        rw [← Algebra.smul_def]
        exact W.smul_mem _ (hx k (mem_erase.mp hk).1)
      unfold row form at hr
      rw [← add_sum_erase _ _ (mem_univ j)] at hr
      have main := W.sub_mem hr rest
      unfold T at main
      rw [add_sub_cancel_right, ← Algebra.smul_def] at main
      simpa only [inv_smul_smul₀ (show A j.1 j ≠ 0 from ha _ _)] using
        W.smul_mem (A j.1 j)⁻¹ main
    · exact hx i hi
  have hc : B.card = Fintype.card (Col I) := by
    simp only [B,T,card_disjSum,card_singleton,card_erase_add_one (mem_univ j),card_univ]
  have ht : inc (∏ k ∈ T, (X k : Pol (Col I))) ≠ 0 :=
    inc_ne (prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)
  apply subset_span
  refine ⟨B,hc,hw,?_⟩
  rw [basisValue, coord, ← mul_prod_erase _ _ (mem_univ j), show B = T.disjSum {j.1} from rfl,
    prod_disjSum, prod_singleton, mul_comm (∏ i ∈ T, arrangement A (.inl i)), map_mul, map_mul]
  exact (inv_div _ _).trans (mul_div_mul_right _ _ ht).symm

end
end TreeSwitchZero.Residue.Forms
