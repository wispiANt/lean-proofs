module

public import Badea.Distortion
public import Minimal.Slots

@[expose] public section

/-! Endpoint geometry. The sum decomposition follows Minimal/Slots.lean
(Anthropic, PBC, 2026, Apache-2.0), with the real graph norm in every term. -/
open IspMinimal
namespace Badea

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {d : ℕ} (g : Geometry K) (φ : K →ₗ[ℂ] ℂ) (l : Fin (d+1) → ℝ)

theorem single_norm (j : Fin (d+1)) (v : K) :
    ‖(slots g φ l).embed (sing j v)‖ = ‖graph g φ (l j) v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), slots_sq, graph_sq,
    Finset.sum_eq_single j]
  · rw [sing_apply_self]
  · intro i _ hi
    simp [sing_apply_ne hi, weight]
  · simp

theorem middle_stretch (j : Fin (d+1)) (b : K) (hb : φ b = Complex.I) (M : ℝ)
    (h : M * ‖g.embed b‖ ≤ l j) :
    ∃ u : Pw d K, u ≠ 0 ∧ M * ‖(slots g φ l).embed u‖ ≤
      ‖(slots g φ l).embed (Complex.I • u)‖ := by
  refine ⟨sing j b, fun he => ?_, ?_⟩
  · have hb0 : b = 0 := by simpa using congrArg (fun x : Pw d K => x j) he
    exact Complex.I_ne_zero (hb.symm.trans (by rw [hb0, map_zero]))
  · rw [← map_smul, single_norm, single_norm]
    exact stretch g φ (l j) b hb M h

theorem endpoint_isometry (hd : 1 ≤ d) (h₀ : l 0 = 0) (h₁ : l (Fin.last d) = 0) (v : K) :
    ‖(slots g φ l).embed (Vmap d K v)‖ = ‖g.embed v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), slots_sq,
    Finset.sum_eq_add_of_mem 0 (Fin.last d) (Finset.mem_univ _) (Finset.mem_univ _)
      (zero_ne_last hd)]
  · have hi : ‖g.embed (isq2 • v)‖ ^ 2 = 1 / 2 * ‖g.embed v‖ ^ 2 := by
      have hn := norm_isq2_sq
      unfold isq2 at *
      rw [Complex.norm_real] at hn
      rw [Complex.coe_smul, map_smul, norm_smul, mul_pow, hn]
    rw [Vmap_apply_zero hd, Vmap_apply_last hd, h₀, h₁]
    simp only [weight, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, hi]
    ring
  · intro i _ hi
    simp [Vmap_apply_ne hi.1 hi.2, weight]

/-- Arbitrarily many independent contractions in undistorted slots, zero elsewhere. -/
theorem placement_bound (A : Fin (d+1) → K →L[ℂ] K)
    (ha : ∀ i v, ‖g.embed (A i v)‖ ≤ ‖g.embed v‖)
    (hz : ∀ i, l i ≠ 0 → A i = 0) (u : Pw d K) :
    ‖(slots g φ l).embed (coord A u)‖ ≤ ‖(slots g φ l).embed u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), slots_sq, slots_sq]
  apply Finset.sum_le_sum
  intro i _
  rw [coord_apply]
  by_cases h : l i = 0
  · simpa [weight, h] using pow_le_pow_left₀ (norm_nonneg _) (ha i (u i)) 2
  · rw [hz i h]
    simp [weight]
    positivity

end Badea
