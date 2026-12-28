module

public import Joined.Recover.BridgeSliceMarginal
public import Joined.Recover.NearestBridgeWidth

@[expose] public section

open Finset Diffuse MeasureTheory ProbabilityTheory
open scoped symmDiff

namespace Window.Recover

/-- The coupling error event for the full slice. -/
def bridgeBad (a : Parameters) (σ : ℝ) (error : ℕ → ℝ) : Set (Row a.n × Vec a.n) :=
  {x | ∃ j ≤ a.n, error j <
    |(Window.prefixCount j x.1 : ℝ)-a.p*j-σ*inner ℝ (prefixVec a.n j) x.2|}

theorem bridgeBad_measurable (a : Parameters) (σ : ℝ) (error : ℕ → ℝ) :
    MeasurableSet (bridgeBad a σ error) := by
  have he : bridgeBad a σ error = ⋃ j : ℕ, ⋃ _ : j ≤ a.n, {x : Row a.n × Vec a.n |
      error j < |(Window.prefixCount j x.1 : ℝ)-a.p*j-σ*inner ℝ (prefixVec a.n j) x.2|} := by
    ext x
    simp [bridgeBad]
  rw [he]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro _
  have hcount : Measurable (fun x : Row a.n × Vec a.n => (Window.prefixCount j x.1 : ℝ)) :=
    (Measurable.of_discrete (f := fun X : Row a.n => (Window.prefixCount j X : ℝ))).comp measurable_fst
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hcount.sub measurable_const).sub
      (measurable_const.mul ((by fun_prop : Continuous (inner ℝ (prefixVec a.n j))).measurable.comp
        measurable_snd))))

/-- Outside the exceptional event, a slice row in D is carried by E. -/
theorem log_width_coupling_event (a : Parameters) (D : Family a.n) (σ : ℝ)
    (error : ℕ → ℝ) :
    (Prod.fst ⁻¹' (D : Set (Row a.n))) \ (Prod.snd ⁻¹' logWidthCarrier a D σ error)
      ⊆ bridgeBad a σ error := by
  intro x hx
  by_contra! hB
  exact hx.2 ⟨x.1,hx.1,fun j hj => by
    have h := abs_le.mp (le_of_not_gt (fun he => hB ⟨j,hj,he⟩))
    linarith only [h.1]⟩

/-- At the nearest cut the good coupling event puts the block between
the two deterministic Gaussian thresholds. -/
theorem bridge_block_bracket (a : Parameters) (K : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (hm : 0 < width a K) (hmn : width a K < a.n) (error : ℕ → ℝ)
    (x : Row a.n × Vec a.n) (hx : x.1 ∈ Window.slice a.n a.d) (hGood : x ∉ bridgeBad a σ error) :
    let m := width a K
    let den := σ*‖prefixVec a.n m‖
    let threshold := ((K : ℝ)-a.p*m)/den
    let width := error m/den
    (inner ℝ (unitPrefix a.n m) x.2 ≤ threshold-width → x.1 ∈ block a K) ∧
    (x.1 ∈ block a K → inner ℝ (unitPrefix a.n m) x.2 ≤ threshold+width) := by
  dsimp only
  let m := width a K
  let v := ‖prefixVec a.n m‖
  let den := σ*v
  have hv : 0 < v := prefixVec_norm_pos hm hmn
  have hden : 0 < den := mul_pos hσ hv
  have hInner : inner ℝ (unitPrefix a.n m) x.2*den =
      σ*inner ℝ (prefixVec a.n m) x.2 := by
    unfold unitPrefix den v
    rw [real_inner_smul_left]
    field_simp [show ‖prefixVec a.n m‖ ≠ 0 from hv.ne'] <;> ring
  have hb : |(Window.prefixCount m x.1 : ℝ)-a.p*m-
      σ*inner ℝ (prefixVec a.n m) x.2| ≤ error m :=
    le_of_not_gt fun h => hGood ⟨m,hmn.le,h⟩
  constructor
  · intro h
    rw [← sub_div] at h
    have he := (le_div_iff₀ hden).mp h
    rw [hInner] at he
    have hp : (Window.prefixCount m x.1 : ℝ) ≤ K := by linarith only [he,(abs_le.mp hb).2]
    exact mem_filter.mpr ⟨hx,by exact_mod_cast hp⟩
  · intro h
    rw [← add_div]
    apply (le_div_iff₀ hden).mpr
    rw [hInner]
    have hp : (Window.prefixCount m x.1 : ℝ) ≤ K := by exact_mod_cast (mem_filter.mp h).2
    linarith only [hp,(abs_le.mp hb).1]

end Window.Recover
