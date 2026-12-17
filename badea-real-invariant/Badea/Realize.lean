module

public import Badea.Endpoints

@[expose] public section

/-! Conjugate the complex-coordinate algebra into bounded real operators. -/
noncomputable section
namespace Badea

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  (g : Geometry E)

def chart := LinearEquiv.ofInjective g.embed g.inj

def represented (A : E →L[ℂ] E) : g.embed.range →L[ℝ] g.embed.range :=
  letI := (chart g).finiteDimensional
  LinearMap.toContinuousLinearMap ((chart g).conj (A.restrictScalars ℝ).toLinearMap)

theorem represented_apply (A : E →L[ℂ] E) (x : E) :
    represented g A (chart g x) = chart g (A x) := by
  change chart g (A ((chart g).symm (chart g x))) = _
  rw [LinearEquiv.symm_apply_apply]

def realize : (E →L[ℂ] E) →ₐ[ℝ] (g.embed.range →L[ℝ] g.embed.range) where
  toFun := represented g
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (chart g).surjective v
    rw [represented_apply]; rfl
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (chart g).surjective v
    rw [represented_apply, zero_apply, map_zero]; rfl
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (chart g).surjective v
    simp only [add_apply, represented_apply, map_add]
  map_mul' A B := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (chart g).surjective v
    rw [represented_apply, mul_apply_eq_comp, mul_apply_eq_comp, represented_apply,
      represented_apply]
  commutes' r := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (chart g).surjective v
    rw [represented_apply]
    exact map_smul (chart g) r x

theorem realize_bound (A : E →L[ℂ] E) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ x, ‖g.embed (A x)‖ ≤ c * ‖g.embed x‖) : ‖realize g A‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  obtain ⟨x, rfl⟩ := (chart g).surjective v
  change ‖represented g A (chart g x)‖ ≤ _
  rw [represented_apply]
  exact ha x

theorem realize_le (A : E →L[ℂ] E) (x : E) :
    ‖g.embed (A x)‖ ≤ ‖realize g A‖ * ‖g.embed x‖ := by
  have h := (represented g A).le_opNorm (chart g x)
  rw [represented_apply] at h
  exact h

open IspMinimal Polynomial
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [FiniteDimensional ℂ K] {d : ℕ}

/-- Operator norm contraction for the actual repeated block. -/
theorem repeat_opNorm (G : Geometry K) (φ : K →ₗ[ℂ] ℂ) (l : Fin (d+1) → ℝ)
    (t : K →L[ℂ] K) (ht : ∀ v, φ (t v) = 0)
    (q : ℂ[X]) (hq : q.coeff 0 = 0) :
    ‖realize (slots G φ l) (lift d (aeval t q))‖ ≤ ‖realize G (aeval t q)‖ :=
  realize_bound _ _ (norm_nonneg (realize G (aeval t q))) (slots_bound G φ l t ht q hq _ (norm_nonneg (realize G (aeval t q)))
    (realize_le G (aeval t q)))

end Badea
