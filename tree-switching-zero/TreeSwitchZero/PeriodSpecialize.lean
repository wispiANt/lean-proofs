module

public import TreeSwitchZero.FormsSpecialize
public import TreeSwitchZero.FirstExchange

@[expose] public section


/-! Last step of Wu and Yang §4.2 in paired coordinates.
Only Δ must be regular at zero. The clearing factor q for the primitive
can vanish there and is removed before evaluation. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section

variable {I J ι : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {e : J → Col I} {s : Finset ι} {w : ι → Vector (Col I)}

omit [DecidableEq I] in
lemma span_smul (A : Paired I) (c : ℝ) {z : RatFun (Col I)} (h : InSpan A z) :
    InSpan A (c • z) := by
  rw [real_smul]
  exact InSpan.scale c h

theorem period_at_zero (A : Paired I) (g : Chart e s w)
    (q Δ : MvPolynomial ι ℝ) (θ : MvPolynomial ι (RatFun (Col I)))
    (x : Poly ι (Vec J (Col I))) (hq : q ≠ 0) (hΔ : constantCoeff Δ ≠ 0)
    (hθ : InSpan A (constantCoeff θ))
    (he : rep ((upper e s w).D x) =
      extend q * (extend Δ - C (∏ j, ratio A j) * θ)) :
    ∃ (z : RatFun (Col I)) (u : Vector (Col I)), InSpan A z ∧
      1 - (∏ j, ratio A j) * z = divergence 0 u := by
  let δ := constantCoeff Δ
  let z := δ⁻¹ • constantCoeff θ
  let y := extend Δ - C (∏ j, ratio A j) * θ
  have hs : origin (rep.symm y) = δ • (1 - (∏ j, ratio A j) * z) := by
    change constantCoeff y = _
    have hd : constantCoeff (extend (V := Col I) Δ) = algebraMap ℝ (RatFun (Col I)) δ := by
      simp [extend, δ]
    unfold y
    rw [map_sub, hd, map_mul, constantCoeff_C]
    rw [smul_sub, Algebra.smul_def δ (1 : RatFun (Col I)), mul_one,
      ← mul_smul_comm, show δ • z = constantCoeff θ from smul_inv_smul₀ hΔ _]
  have he' : rep ((upper e s w).D x) = extend q * rep (rep.symm y) := by
    rw [AddEquiv.apply_symm_apply]
    exact he
  obtain ⟨u,hu⟩ := g.evaluate hq _ x he' hΔ hs
  obtain ⟨v,hv⟩ := project e u
  exact ⟨z,v,span_smul A _ hθ, by simpa [divergence, op] using hu.trans hv⟩

end
end TreeSwitchZero.Residue.Forms
