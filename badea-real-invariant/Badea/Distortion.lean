module

public import Mathlib

@[expose] public section

/-! Real squared norms on auxiliary complex coordinates. No isometry assumption on i. -/
noncomputable section
open Polynomial
namespace Badea

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- An algebraic realization in a real inner product space. -/
structure Geometry (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  H : Type
  [group : NormedAddCommGroup H]
  [hilbert : InnerProductSpace ℝ H]
  embed : E →ₗ[ℝ] H
  inj : Function.Injective embed

attribute [instance] Geometry.group Geometry.hilbert

variable (g : Geometry E) (φ : E →ₗ[ℂ] ℂ) (L : ℝ)

def weight (v : E) : ℝ := ‖g.embed v‖ ^ 2 + (L * (φ v).re) ^ 2

def graph : E →ₗ[ℝ] WithLp 2 (g.H × ℝ) :=
  (WithLp.linearEquiv 2 ℝ (g.H × ℝ)).symm.toLinearMap.comp
    (g.embed.prod (L • (Complex.reLm.comp (φ.restrictScalars ℝ))))

theorem graph_injective : Function.Injective (graph g φ L) := by
  intro a b h
  exact g.inj (congrArg (fun z : WithLp 2 (g.H × ℝ) => z.ofLp.1) h)

theorem graph_sq (v : E) : ‖graph g φ L v‖ ^ 2 = weight g φ L v := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖g.embed v‖ ^ 2 + ‖L * (φ v).re‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]; rfl

theorem stretch (b : E) (hb : φ b = Complex.I) (M : ℝ)
    (hL : M * ‖g.embed b‖ ≤ L) :
    M * ‖graph g φ L b‖ ≤ ‖graph g φ L (Complex.I • b)‖ := by
  have he : ‖graph g φ L b‖ = ‖g.embed b‖ := by
    have h := graph_sq g φ L b
    simp [weight, hb] at h
    nlinarith [norm_nonneg (graph g φ L b), norm_nonneg (g.embed b)]
  rw [he]
  apply hL.trans
  have h := graph_sq g φ L (Complex.I • b)
  simp [weight, hb, Complex.I_mul_I] at h
  nlinarith [sq_nonneg ‖g.embed (Complex.I • b)‖, norm_nonneg (graph g φ L (Complex.I • b))]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem output_zero (t : E →L[ℂ] E) (ht : ∀ v, φ (t v) = 0)
    (q : ℂ[X]) (hq : q.coeff 0 = 0) (v : E) : φ (aeval t q v) = 0 := by
  obtain ⟨r, rfl⟩ := X_dvd_iff.mpr hq
  rw [map_mul, aeval_X, mul_apply_eq_comp]
  exact ht _

omit [IsScalarTower ℝ ℂ E] in
/-- Arbitrary slot weights, in particular a single distorted middle slot. -/
theorem repetition {ι : Type} [Fintype ι] (l : ι → ℝ)
    (t : E →L[ℂ] E) (ht : ∀ v, φ (t v) = 0)
    (q : ℂ[X]) (hq : q.coeff 0 = 0) (c : ℝ)
    (hc : ∀ v, ‖g.embed (aeval t q v)‖ ≤ c * ‖g.embed v‖) (u : ι → E) :
    ∑ i, weight g φ (l i) (aeval t q (u i)) ≤ c ^ 2 * ∑ i, weight g φ (l i) (u i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [weight, output_zero φ t ht q hq, Complex.zero_re, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  calc
    _ ≤ (c * ‖g.embed (u i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc _) _
    _ ≤ c ^ 2 * (‖g.embed (u i)‖ ^ 2 + (l i * (φ (u i)).re) ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- Nilpotence supplies the quotient direction, without choosing a Jordan basis. -/
theorem quotient_direction [Nontrivial E] (t : E →L[ℂ] E) {d : ℕ} (ht : t ^ d = 0) :
    ∃ f : E →ₗ[ℂ] ℂ, (∀ x, f (t x) = 0) ∧ ∃ b, f b = Complex.I := by
  let p := LinearMap.range t.toLinearMap
  have hp : p ≠ ⊤ := by
    intro h
    have hs : Function.Surjective t := LinearMap.range_eq_top.mp h
    have hall : ∀ n : ℕ, Function.Surjective (t ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact Function.surjective_id
      | succ n ih => rw [pow_succ]; exact ih.comp hs
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    obtain ⟨y, hy⟩ := hall d x
    rw [ht] at hy
    exact hx hy.symm
  obtain ⟨x, hx⟩ : ∃ x, x ∉ p := by
    by_contra! h
    exact hp (eq_top_iff.mpr fun x _ => h x)
  have hq : p.mkQ x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero p).mp h)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hq
  refine ⟨f.comp p.mkQ, fun v => ?_, Complex.I • x, ?_⟩
  · have hv : p.mkQ (t v) = 0 := (Submodule.Quotient.mk_eq_zero p).mpr ⟨v, rfl⟩
    rw [LinearMap.comp_apply, hv, map_zero]
  · rw [map_smul, LinearMap.comp_apply, hf, smul_eq_mul, mul_one]

section Slots
variable {ι : Type} [Fintype ι] (l : ι → ℝ)

/-- Iterate the distortion using the original coordinates and a new real realization. -/
def slots : Geometry (PiLp 2 (fun _ : ι => E)) where
  H := PiLp 2 (fun _ : ι => WithLp 2 (g.H × ℝ))
  embed := {
    toFun := fun v => WithLp.toLp 2 fun i => graph g φ (l i) (v i)
    map_add' := by intro v w; apply PiLp.ext; intro i; simp
    map_smul' := by intro r v; apply PiLp.ext; intro i; simp }
  inj := by
    intro v w h
    exact PiLp.ext fun i => graph_injective g φ (l i) (congrArg
      (fun z : PiLp 2 (fun _ : ι => WithLp 2 (g.H × ℝ)) => z i) h)

theorem slots_sq (v : PiLp 2 (fun _ : ι => E)) :
    ‖(slots g φ l).embed v‖ ^ 2 = ∑ i, weight g φ (l i) (v i) := by
  change ‖(WithLp.toLp 2 fun i => graph g φ (l i) (v i) :
    PiLp 2 (fun _ : ι => WithLp 2 (g.H × ℝ)))‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => graph_sq g φ (l i) (v i)

theorem slots_bound (t : E →L[ℂ] E) (ht : ∀ v, φ (t v) = 0)
    (q : ℂ[X]) (hq : q.coeff 0 = 0) (c : ℝ) (hc₀ : 0 ≤ c)
    (hc : ∀ v, ‖g.embed (aeval t q v)‖ ≤ c * ‖g.embed v‖)
    (v : PiLp 2 (fun _ : ι => E)) :
    ‖(slots g φ l).embed (WithLp.toLp 2 fun i => aeval t q (v i))‖ ≤
      c * ‖(slots g φ l).embed v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc₀ (norm_nonneg _)), mul_pow,
    slots_sq, slots_sq]
  exact repetition g φ l t ht q hq c hc (fun i => v i)

end Slots
end Badea
