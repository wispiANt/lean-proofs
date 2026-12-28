module

public import Joined.G4WindowSetup
public import Joined.Recover.SectionInputs

@[expose] public section

open Filter Finset MeasureTheory Diffuse
open scoped Topology

namespace Window.Recover

/-- The logarithmic correction has the prescribed prefix profile and vanishing energy. -/
theorem section_translation {s : Sequence} (hs : s.Base) (σ : SectionSpec s)
    (hscale : σ.scale) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      (∑ j : Fin (σ.middle i), (σ.translation i) j) = 0 ∧
      (∀ y ≤ σ.middle i, σ.noiseScale i * inner ℝ (prefixVec (σ.middle i) y)
        (σ.translation i) = σ.f i y) ∧
      ‖σ.translation i‖^2 ≤ C*(s.params i).r/σ.L₀ i) ∧
    Tendsto (fun i => ‖σ.translation i‖) atTop (𝓝 0) := by
  have hbound : ∀ᶠ i in atTop,
      (∑ j : Fin (σ.middle i), (σ.translation i) j) = 0 ∧
      (∀ y ≤ σ.middle i, σ.noiseScale i * inner ℝ (prefixVec (σ.middle i) y)
        (σ.translation i) = σ.f i y) ∧
      ‖σ.translation i‖^2 ≤ (8 * σ.C₀^2) * ((s.params i).r / σ.L₀ i) := by
    filter_upwards [G4_sigma_bounds s hs] with i hi
    have hr : 0 < (s.params i).r :=
      lt_of_lt_of_le (by decide : (0 : ℕ) < 3) (hs.1 i).1.1
    have hL : 1 ≤ σ.L₀ i :=
      (by exact_mod_cast hr : (1 : ℝ) ≤ (s.params i).r).trans (hscale.2.1 i)
    exact correction_logarithmic (σ.middle i) (s.params i).r (σ.noiseScale i)
      σ.C₀ (σ.L₀ i) hr hi.2.1 hL
  have hC := σ.C₀_pos
  refine ⟨⟨8 * σ.C₀^2, by positivity, hbound.mono ?_⟩, ?_⟩
  · intro i hi
    simpa only [mul_div_assoc] using hi
  have hratio : Tendsto (fun i => ((s.params i).r : ℝ) / σ.L₀ i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_div] using (tendsto_inv_atTop_zero.comp hscale.2.2.1)
  have henergy : Tendsto (fun i => ‖σ.translation i‖^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
      (hbound.mono fun _ hi => hi.2.2)
    simpa only [mul_zero] using hratio.const_mul (8 * σ.C₀^2)
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using henergy.sqrt

/-- Both section carriers are closed under directions with nonpositive prefix values. -/
theorem section_carrier_add {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (τ : EndType (σ.B i)) (w : Vec (σ.middle i))
    (hw : ∀ j ≤ σ.middle i, inner ℝ (prefixVec (σ.middle i) j) w ≤ 0) :
    (∀ g ∈ σ.carrier₀ i τ, g+w ∈ σ.carrier₀ i τ) ∧
    (∀ g ∈ σ.carrier i τ, g+w ∈ σ.carrier i τ) := by
  have hbase : ∀ g ∈ σ.carrier₀ i τ, g+w ∈ σ.carrier₀ i τ := by
    intro g hg
    obtain ⟨ht, X, hX, htype, hprefix⟩ := hg
    refine ⟨ht, X, hX, htype, ?_⟩
    intro j hj
    rw [inner_add_right, mul_add]
    have hnoise : 0 ≤ σ.noiseScale i := Real.sqrt_nonneg _
    linarith only [hprefix j hj, mul_nonpos_of_nonneg_of_nonpos hnoise (hw j hj)]
  refine ⟨hbase, ?_⟩
  intro g hg
  obtain ⟨x, hx, b, hb, rfl⟩ := hg
  refine ⟨x+w, hbase x hx, b, hb, ?_⟩
  abel

end Window.Recover
