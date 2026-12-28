module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

open scoped ContDiff

namespace Window.Pairs
noncomputable section

set_option maxHeartbeats 600000 in
/-- Restriction to a fixed sum coordinate, followed by pulling the
result back to the contrast and sum plane, does not enlarge the jet
bounds. Subtracting this tail gives the strip-supported part in §32.4. -/
theorem tail_profile_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : ℝ × ℝ → F) (m : ℕ) (hG : ContDiff ℝ m G)
    (C c : ℝ)
    (hB : ∀ i ≤ m, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i G p‖ ≤ C * Real.exp (-c*p.1^2))
    (htail : ∀ t w, 2 ≤ |w| → G (t,w) = G (t,2)) :
    let T := fun t : ℝ => G (t,2)
    let R := fun p : ℝ × ℝ => G p - T p.1
    ContDiff ℝ m T ∧ ContDiff ℝ m R ∧
      (∀ i ≤ m, ∀ t, ‖iteratedFDeriv ℝ i T t‖ ≤ C * Real.exp (-c*t^2)) ∧
      (∀ i ≤ m, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i R p‖ ≤ 2*C * Real.exp (-c*p.1^2)) ∧
      ∀ p : ℝ × ℝ, 2 ≤ |p.2| → R p = 0 := by
  intro T R
  let H : ℝ × ℝ → F := fun p => G (p + (0,2))
  let L : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  let π : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ ℝ ℝ
  have hπ : ‖π‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  have hH : ContDiff ℝ m H := hG.comp (contDiff_id.add contDiff_const)
  have hT' : T = H ∘ L := by funext t; simp [T,H,L]
  have hT : ContDiff ℝ m T := by rw [hT']; exact hH.comp L.contDiff
  have hPull : ContDiff ℝ m (T ∘ π) := hT.comp π.contDiff
  have hR : ContDiff ℝ m R := hG.sub hPull
  have hTb (i : ℕ) (hi : i ≤ m) (t : ℝ) :
      ‖iteratedFDeriv ℝ i T t‖ ≤ C * Real.exp (-c*t^2) := by
    rw [hT', L.iteratedFDeriv_comp_right hH t (by exact_mod_cast hi)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans ?_
    rw [show iteratedFDeriv ℝ i H (L t) = iteratedFDeriv ℝ i G (L t+(0,2)) by
      exact iteratedFDeriv_comp_add_right i (0,2) (L t)]
    rw [show L t + (0,2) = (t,2) by change (t + 0, 0 + 2) = _; simp]
    exact hB i hi (t,2)
  refine ⟨hT,hR,hTb,?_,?_⟩
  · intro i hi p
    have hi' : (i : ℕ∞ω) ≤ m := by exact_mod_cast hi
    have hB' : ‖iteratedFDeriv ℝ i (T ∘ π) p‖ ≤ C * Real.exp (-c*p.1^2) := by
      rw [π.iteratedFDeriv_comp_right hT p hi']
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hπ)).trans
        (hTb i hi (π p))
    change ‖iteratedFDeriv ℝ i (G - T ∘ π) p‖ ≤ _
    rw [iteratedFDeriv_sub (hG.of_le hi') (hPull.of_le hi'), Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    linarith only [hB i hi p, hB']
  · rintro ⟨t,w⟩ hp
    exact sub_eq_zero.mpr (htail t w hp)

end
end Window.Pairs
