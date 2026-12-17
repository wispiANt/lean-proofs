module
public import SeparableBalls.Sections
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic.Module
@[expose] public section
noncomputable section
namespace SeparableBalls
open MeasureTheory Metric Set Module
open scoped RealInnerProductSpace
open Submodule
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Frame (d : ℕ) := WithLp 2 (ℝ × Space (d-1)) ≃ₗᵢ[ℝ] Space d
theorem frame_exists {d : ℕ} (hd : 3 ≤ d) (e : Space d) (he : ‖e‖ = 1) :
    ∃ L : Frame d, L (WithLp.toLp 2 (1,0)) = e := by
  let X := WithLp 2 (ℝ × Space (d-1))
  have hx : finrank ℝ X = d := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Space (d-1))).finrank_eq, finrank_prod]
    simp [Space]; omega
  let L : Frame d := ((stdOrthonormalBasis ℝ X).reindex (finCongr hx)).repr
  let z : X := WithLp.toLp 2 (1,0)
  have hz : ‖L z‖ = ‖e‖ := by
    rw [he, L.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
    simp [z]
  exact ⟨L.trans (ℝ ∙ (L z - e))ᗮ.reflection, Submodule.reflection_sub hz⟩

variable {d : ℕ} (L : Frame d)
def flat (y : Space (d-1)) := L (WithLp.toLp 2 (0,y))
def axis := L (WithLp.toLp 2 (1,0))

@[simp] lemma flat_zero : flat L 0 = 0 := L.map_zero

@[simp] lemma flat_smul (r : ℝ) (y : Space (d-1)) : flat L (r • y) = r • flat L y := by
  unfold flat
  rw [← map_smul]
  congr 1
  apply WithLp.ofLp_injective
  simp

@[simp] lemma flat_add (x y : Space (d-1)) : flat L (x+y) = flat L x + flat L y := by
  unfold flat
  rw [← map_add]
  congr 1
  apply WithLp.ofLp_injective
  simp

lemma coord (t : ℝ) (y : Space (d-1)) :
    t • axis L + flat L y = L (WithLp.toLp 2 (t,y)) := by
  unfold axis flat
  rw [← map_smul, ← map_add]
  congr 1
  apply WithLp.ofLp_injective
  simp

lemma pyth (t : ℝ) (y : Space (d-1)) :
    ‖t • axis L + flat L y‖ ^ 2 = t^2 + ‖y‖^2 := by
  rw [coord, L.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp

@[simp] lemma flat_norm (y : Space (d-1)) : ‖flat L y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simpa using pyth L 0 y

@[simp] lemma axis_norm : ‖axis L‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  simpa using pyth L 1 0

@[simp] lemma flat_perp (y : Space (d-1)) : ⟪flat L y, axis L⟫ = 0 := by
  simp [flat, axis, L.inner_map_map, WithLp.prod_inner_apply]

def slice (p : Space d) (K : Set (Space d)) (t : ℝ) : Set (Space (d-1)) :=
  {y | p + t • axis L + flat L y ∈ K}

def area (p : Space d) (K : Set (Space d)) (t : ℝ) := volume.real (slice L p K t)
variable (p : Space d) {K : Set (Space d)}

lemma slice_compact (h : IsCompact K) (t : ℝ) : IsCompact (slice L p K t) := by
  have hi : Isometry (flat L) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, sub_eq_add_neg, sub_eq_add_neg, ← flat_norm L (x + -y), ← neg_one_smul ℝ y,
      flat_add, flat_smul, neg_one_smul]
  exact ((isometry_add_left _).comp hi).isClosedEmbedding.isCompact_preimage h

lemma slice_convex (h : Convex ℝ K) (t : ℝ) : Convex ℝ (slice L p K t) := by
  intro x hx y hy a b ha hb hab
  change p + t • axis L + flat L (a • x + b • y) ∈ K
  rw [flat_add, flat_smul, flat_smul]
  have he := h (x := p + t • axis L + flat L x) hx (y := p + t • axis L + flat L y) hy ha hb hab
  convert he using 1
  rw [show b = 1-a by linarith]
  module

lemma slice_volume (h : IsCompact K) :
    Integrable (area L p K) ∧ (∫ t, area L p K t) = volume.real K := by
  have hf : MeasurePreserving (fun z : ℝ × Space (d-1) =>
      p + z.1 • axis L + flat L z.2) (volume.prod volume) volume := by
    simp_rw [add_assoc, coord]
    exact (measurePreserving_add_left volume p).comp
      (L.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ _))
  exact sections hf h

end SeparableBalls
