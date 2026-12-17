module

public import Badea.ConcreteSlots

@[expose] public section
open IspMinimal
namespace Badea

private theorem sq_bound {R : Type} [NormedRing R] (y z : R) (ε : ℝ)
    (he : ε ≤ 1) (hz : ‖z‖ ≤ 1) (h : ‖y-z‖ ≤ ε) : ‖y^2-z^2‖ ≤ 3 * ε := by
  have hy : ‖y‖ ≤ 2 := by linarith [norm_sub_norm_le y z]
  have hh : y^2-z^2 = y*(y-z) + (y-z)*z := by noncomm_ring
  rw [hh]
  refine (norm_add_le _ _).trans ?_
  have e := (norm_nonneg _).trans h
  exact (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hy h (norm_nonneg _) (by norm_num)))
    ((norm_mul_le _ _).trans (mul_le_mul h hz (norm_nonneg _) e))).trans (by linarith)

private theorem phase_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J y z : V →L[ℝ] V) (ε C : ℝ) (he : ε ≤ 1) (hC : 0 < C)
    (hj : ‖J‖ ≤ C) (hz : ‖z‖ ≤ 1) (h : ‖y-z‖ ≤ ε) :
    ‖J * (y^2-z^2)‖ ≤ C * (3*ε) :=
  (norm_mul_le J _).trans (mul_le_mul hj (sq_bound y z ε he hz h) (norm_nonneg _) hC.le)

private theorem mulI_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    ‖Complex.I • (1 : V →L[ℂ] V)‖ ≤ 1 := by
  rw [norm_smul, Complex.norm_I, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact le_rfl

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

private theorem neg_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E) (h : ‖A‖ ≤ 1) : ‖-A‖ ≤ 1 := by rwa [norm_neg]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem phase_radius (g : Geometry K) (φ : K →ₗ[ℂ] ℂ) (L : ℝ)
    (t : K →L[ℂ] K) (ht : ‖realize g t‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d : ℕ) (l : Fin (d+1) → ℝ), (∀ i, l i = 0 ∨ l i = L) →
      l 0 = 0 → l (Fin.last d) = 0 → ∀ y : Pw d K →L[ℂ] Pw d K,
      let G := slots g φ l
      ‖realize G y - realize G (endPair d (-t) t)‖ ≤ η →
      ‖realize G (Complex.I • y^2) -
        realize G (endPair d (Complex.I • t^2) (Complex.I • t^2))‖ ≤ δ := by
  obtain ⟨C,hC,h⟩ := uniform_comparison g φ L
  let η := min 1 (δ / (3*C))
  have he : 0 < η := by unfold η; positivity
  refine ⟨η,he,?_⟩
  intro d l hl h₀ h₁ y G hy
  let z := endPair d (-t) t
  have hz : ‖realize G z‖ ≤ 1 :=
    endPair_bound g φ l h₀ h₁ _ _ (by rw [map_neg]; exact neg_bound _ ht) ht
  have heq : endPair d (Complex.I • t^2) (Complex.I • t^2) = Complex.I • z^2 := by
    unfold z
    rw [pow_two (endPair _ _ _), endPair_mul, neg_mul_neg, endPair_smul, pow_two]
  let J := Complex.I • (1 : Pw d K →L[ℂ] Pw d K)
  have hj : ‖realize G J‖ ≤ C :=
    (h d l hl J).trans (mul_le_of_le_one_right hC.le mulI_norm)
  have hi (A : Pw d K →L[ℂ] Pw d K) : Complex.I • A = J * A := by
    unfold J; rw [smul_mul_assoc, one_mul]
  rw [heq, hi, hi (z^2), map_mul, map_mul, ← mul_sub, map_pow, map_pow]
  refine (phase_bound (realize G J) (realize G y) (realize G z) η C (min_le_left _ _) hC hj hz hy).trans ?_
  have hη := (le_div_iff₀ (by positivity : 0 < 3*C)).mp
    (show η ≤ δ/(3*C) from min_le_right _ _)
  linarith

end Badea
