module

public import Badea.Completion

@[expose] public section

/-! The extension by zero off an embedded stage preserves products and
positive powers. Its value on the identity is the projection to the stage. -/

open Filter Topology Module

noncomputable section
namespace Badea

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extend a stage operator to the completion by projection. -/
def extendStage (J : E →ₗᵢ[ℝ] H) (P : H →L[ℝ] E) :
    (E →L[ℝ] E) →ₗ[ℝ] (H →L[ℝ] H) where
  toFun A := J.toContinuousLinearMap.comp (A.comp P)
  map_add' A B := by ext x; exact J.map_add _ _
  map_smul' a A := by ext x; exact J.map_smul _ _

variable (J : E →ₗᵢ[ℝ] H) (P : H →L[ℝ] E)

theorem extendStage_apply (A : E →L[ℝ] E) (x : H) :
    extendStage J P A x = J (A (P x)) := rfl

theorem extendStage_at (hp : ∀ x, P (J x) = x) (A : E →L[ℝ] E) (x : E) :
    extendStage J P A (J x) = J (A x) := by rw [extendStage_apply, hp]

theorem extendStage_norm (hp : ∀ x, P (J x) = x) (hP : ‖P‖ ≤ 1) (A : E →L[ℝ] E) :
    ‖extendStage J P A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [extendStage_apply, J.norm_map]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((P.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hP)) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := (extendStage J P A).le_opNorm (J x)
    rwa [extendStage_at J P hp, J.norm_map, J.norm_map] at h

theorem extendStage_mul (hp : ∀ x, P (J x) = x) (A B : E →L[ℝ] E) :
    extendStage J P (A * B) = extendStage J P A * extendStage J P B := by
  ext x
  rw [mul_apply_eq_comp, extendStage_apply J P B, extendStage_at J P hp]
  rfl

theorem extendStage_pow (hp : ∀ x, P (J x) = x) (A : E →L[ℝ] E)
    (d : ℕ) (hd : 0 < d) :
    extendStage J P (A ^ d) = (extendStage J P A) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih => rw [pow_succ, extendStage_mul J P hp, ih, pow_succ]

section Sequence
variable {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℝ (K n)]

theorem completion_infinite (J : ∀ n, K n →ₗᵢ[ℝ] H)
    (hd : ∀ m : ℕ, ∃ n, m < finrank ℝ (K n)) : ¬ FiniteDimensional ℝ H := by
  intro h
  obtain ⟨n,hn⟩ := hd (finrank ℝ H)
  exact hn.not_ge <|
    LinearMap.finrank_le_finrank_of_injective (f := (J n).toLinearMap) (J n).injective

/-- Orthogonal projections onto the finite stages tend strongly to the identity. -/
theorem projections_tendsto (J : ∀ n, K n →ₗᵢ[ℝ] H) (P : ∀ n, H →L[ℝ] K n)
    (hm : Monotone (fun n => Set.range (J n))) (hd : Dense (⋃ n, Set.range (J n)))
    (hP : ∀ n, ‖P n‖ ≤ 1) (hp : ∀ n x, P n (J n x) = x) (x : H) :
    Tendsto (fun n => J n (P n x)) atTop (𝓝 x) := by
  let U := fun n => (J n).toContinuousLinearMap.comp (P n)
  have hu (n : ℕ) : ‖U n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖J n (P n y)‖ ≤ _
    rw [(J n).norm_map]
    exact (P n).le_of_opNorm_le (hP n) y
  refine strong_of_dense hd U 1 1 hu ?_ x
  intro y hy
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨v,rfl⟩ := hm hn hk
  change J n v = J n (P n (J n v))
  rw [hp]

end Sequence
end Badea
