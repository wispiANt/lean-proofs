module

public import Badea.Perturb
public import Badea.Reach

@[expose] public section

/-! Joint choice of the chain, polynomial transfer, phase and reach constant. -/
open IspMinimal Polynomial
open scoped InnerProductSpace
namespace Badea

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
theorem chain_step {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (g : Geometry K) (φ : K →ₗ[ℂ] ℂ)
    (t : K →L[ℂ] K) (q : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q)
    (hk : ∀ x, φ (t x) = 0) (hc : ‖realize g t‖ < 1)
    (r : ℝ) (hr : 0 < r) (F : Finset ℂ[X]) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, 2 * q + 2 ≤ d + 1 ∧ ∃ w : Fin (d + 1) → ℂ,
      w 0 = -1 ∧ w (Fin.last d) = 1 ∧
      (∀ j, j ≠ 0 → j ≠ Fin.last d → ‖w j‖ ≤ r) ∧
      ∀ (l : Fin (d+1) → ℝ) (κ : ℂ), κ ≠ 0 →
      let G := slots g φ l
      ∃ s : Pw d K →L[ℂ] Pw d K, IsBlock s (q * (d+1)) ∧ ‖realize G s‖ < 1 ∧
        (∀ p ∈ F, ‖realize G (aeval s p) - realize G (lift d (aeval t p))‖ < δ) ∧
        (∃ a : ℝ, 0 < a ∧ s ^ q = ((a : ℂ) * (1 + Complex.I)) • yOp t w κ ∧
          (2 * a^2)⁻¹ • (realize G s) ^ (2*q) =
            realize G (Complex.I • (yOp t w κ)^2)) ∧
        ∃ μ : ℝ, 0 < μ ∧ ∀ v z : Pw d K, ‖G.embed v‖ ≤ 2 → ‖G.embed z‖ ≤ 2 →
          1/4 ≤ ‖g.embed (v 0)‖ → 1/4 ≤ ‖g.embed (z (Fin.last d))‖ →
          ∃ A ∈ Alg2 s, ‖realize G A‖ ≤ 1 ∧ μ ≤ ⟪G.embed z, G.embed (A v)⟫_ℝ := by
  obtain ⟨d,hd,w,h₀,h₁,hw,h⟩ := long_chain t q ht hq r hr
  refine ⟨d,hd,w,h₀,h₁,hw,?_⟩
  intro l κ hκ G
  obtain ⟨R,hR⟩ := h κ hκ
  have ht' : ‖realize G (lift d t)‖ < 1 := by
    have hrep := repeat_opNorm g φ l t hk X (by simp)
    rw [aeval_X] at hrep
    exact hrep.trans_lt hc
  obtain ⟨s,hs,hsc,hf,a,ha,hpow,hphase⟩ :=
    perturb (d := d) G (lift d t) R (yOp t w κ) q hR ht' F δ hδ
  refine ⟨s,hs,hsc,?_,⟨a,ha,hpow,hphase⟩,?_⟩
  · intro p hp
    simpa only [aeval_lift] using hf p hp
  · exact real_reach g φ l t q ht.pow_eq_zero hq (by omega) w κ _ s hs hpow

end Badea
