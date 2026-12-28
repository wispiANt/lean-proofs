module

public import FixedProof.MaskGrowth
public import FixedProof.ExponentJets

@[expose] public section

open Finset Function
open scoped ContDiff

namespace Nonlinear

variable {r : ℕ}

/-- Translating the cutoff argument does not cost any power of the cutoff
in the spatial derivatives of the saturation. -/
theorem saturation_affine_jet (r : ℕ) (j : Fin r) (B : ℝ) (N : ℕ) :
    ∃ C > 0, ∀ β : ℝ, |β| ≤ B → ∀ k ≤ N, ∀ z : ℝ, ∀ x : Fin r → ℝ,
      ‖iteratedFDeriv ℝ k (fun v => saturation (β * (z - v j))) x‖ ≤ C := by
  obtain ⟨C, hC, tail⟩ := saturation_bounded_derivatives N
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j
  let R := max 1 (B * ‖P‖)
  have R1 : 1 ≤ R := le_max_left _ _
  refine ⟨C * R ^ N, by positivity, ?_⟩
  intro β hβ k hk z x
  let L := (-β) • P
  have hL : ‖L‖ ≤ R := by
    have Lb : ‖L‖ ≤ |β| * ‖P‖ := by
      simpa only [L, Real.norm_eq_abs, abs_neg] using (norm_smul_le (-β) P)
    exact Lb.trans ((mul_le_mul_of_nonneg_right hβ (norm_nonneg _)).trans (le_max_right _ _))
  let g := fun u : ℝ => saturation (β * z + u)
  have gS : ContDiff ℝ ∞ g := smooth_saturation.comp (contDiff_const.add contDiff_id)
  have eq : (fun v : Fin r → ℝ => saturation (β * (z - v j))) = g ∘ L := by
    ext v
    change saturation (β * (z - v j)) = saturation (β * z + (-β) * v j)
    congr 1
    ring
  rw [eq, L.iteratedFDeriv_comp_right gS x (by simp)]
  have gB : ‖iteratedFDeriv ℝ k g (L x)‖ ≤ C := by
    unfold g
    rw [iteratedFDeriv_comp_add_left]
    exact tail k hk _
  calc
    _ ≤ ‖iteratedFDeriv ℝ k g (L x)‖ * ∏ _ : Fin k, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C * R ^ N := by
      rw [prod_const, card_univ, Fintype.card_fin]
      gcongr
      exact (pow_le_pow_left₀ (norm_nonneg _) hL k).trans
        (pow_le_pow_right₀ R1 hk)

theorem norm_sq_le_energy (x : Fin r → ℝ) : ‖x‖ ^ 2 ≤ ∑ l, x l ^ 2 := by
  have E0 : 0 ≤ ∑ l, x l ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖x‖ ≤ Real.sqrt (∑ l, x l ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun l => x l ^ 2)
      (fun l _ => sq_nonneg _) (mem_univ j))
  calc
    _ ≤ (Real.sqrt (∑ l, x l ^ 2)) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt E0

end Nonlinear
