module

public import Joined.Recover.BoundedWidthFinish
public import Joined.Recover.SectionInputs

@[expose] public section

open Filter MeasureTheory Diffuse
open scoped Topology

namespace Window.Recover

/-- In the unbounded-variance branch of §7, divide the absolute price
threshold by the test scale and apply the full §6.2 transfer. -/
theorem bounded_width_diffuse_branch (s : Sequence) (hb : s.Base)
    (σ : SectionSpec s) (hScale : σ.scale) (hB : Tendsto σ.B atTop atTop)
    (hTransfer : SectionTransferAt σ.C₀) (hPoisson : σ.poissonClose)
    (hLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      1/2-ε ≤ sliceFamilyMass (s.params i) (s.family i))
    (marks : ∀ i, EndCell (σ.B i) → ℝ) (v : ∀ i, Vec (σ.middle i))
    (hMarks : ∀ i c, |marks i c| ≤ 1) (ε : ℕ → ℝ)
    (hP : Tendsto (fun i => Real.sqrt (σ.testVariance i (marks i) (v i))) atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0))
    (hPrice : Tendsto (fun i =>
      let P := Real.sqrt (σ.testVariance i (marks i) (v i))
      σ.mass i (fun τ => σ.carrier i τ ∩ {g |
        -(s.params i).lam+ε i*P < σ.endScore i (marks i) τ+inner ℝ (v i) g})) atTop (𝓝 0)) :
    s.Diffuse ∧ Tendsto (fun i => sliceFamilyMass (s.params i) (s.family i)) atTop (𝓝 (1/2)) := by
  apply hTransfer s hb σ rfl hScale (Or.inr hB) hLower marks v hMarks
  · intro hZero
    have h := (hB.eventually (eventually_ge_atTop 1)).exists
    obtain ⟨i,hi⟩ := h
    rw [hZero i] at hi
    omega
  · exact fun _ => ⟨hP,hPoisson⟩
  · exact hε
  · refine squeeze_zero' (Eventually.of_forall (fun _ => ?_)) ?_ hPrice
    · unfold SectionSpec.mass
      positivity
    · filter_upwards [hP.eventually (eventually_ge_atTop 1)] with i hi
      let P := Real.sqrt (σ.testVariance i (marks i) (v i))
      have hp : 0 < P := lt_of_lt_of_le zero_lt_one hi
      have hl : 0 ≤ (s.params i).lam := by
        unfold Parameters.lam
        positivity
      unfold SectionSpec.mass
      apply Finset.sum_le_sum
      intro τ _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply measureReal_mono (h₂ := measure_ne_top _ _)
      intro g hg
      refine ⟨hg.1,?_⟩
      have he := (lt_div_iff₀ hp).mp hg.2
      change -(s.params i).lam+ε i*P < _
      linarith only [he,hl]

/-- The limiting lower benchmark for the star forces the phase inequality
when the diffuse branch has limiting density one half. -/
theorem diffuse_phase_lower (D C : ℕ → ℝ) {lam₀ : ℝ}
    (hD : Tendsto D atTop (𝓝 (1/2))) (hC : Tendsto C atTop (𝓝 (Real.exp (-lam₀))))
    (hDom : ∀ᶠ i in atTop, C i ≤ D i) : Real.log 2 ≤ lam₀ := by
  have he := le_of_tendsto_of_tendsto hC hD hDom
  have hh := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp,show (1/2 : ℝ)=(2 : ℝ)⁻¹ by norm_num,Real.log_inv] at hh
  linarith only [hh]

end Window.Recover
