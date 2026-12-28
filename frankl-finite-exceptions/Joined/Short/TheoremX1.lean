module

public import Joined.Short.SecondCase
public import Joined.Window.DiffuseConclusion
public import Joined.Window.WidthChange
public import Joined.Window.WidthTransfer

@[expose] public section

/-! Theorem X1 from Summary 27.2. -/

open Finset Filter Window WindowRanks LastTools
open scoped Topology BigOperators

namespace WindowShort

/-- **Summary 27.2** in the setting of X1: at every width `K` supplied by 22.2 from a width
`K₀` as in X1, some clip has the listed properties on the scale of the transition. `Short.X1Complete`
proves Theorem X1 without it. -/
def Summary_27_2 (c₁ δ₀ : ℝ) : Prop :=
  ∀ (s : Sequence) (K₀ K : ℕ → ℕ), s.Base → s.Maximum → PureWidths s K₀ → RelClose s K₀ →
    AssumptionA s K₀ c₁ →
    let b i := Split.pure (s.params i) (K₀ i)
    let short := ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ShortWidth s δ₀ K₀ i ≤ (K₀ i : ℝ) ^ (1 / (1 + 1) - ρ)
    ((∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ (b i).ell * (b i).P) ∨ short) →
    (¬ Tendsto (fun i => (b i).α / (b i).β) atTop (𝓝 1) → short) →
    PureWidths s K → RelClose s K →
    Tendsto (fun i => (K i : ℝ) / (K₀ i : ℝ)) atTop (𝓝 1) →
    LittleO (fun i => (K i : ℝ) - K₀ i)
      (fun i => ((Split.pure (s.params i) (K₀ i)).H ^ 2)⁻¹) →
    (∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ ShortWidth s δ₀ K₀ i) →
    MinimalWidth s δ₀ K →
    ∃ (M L : ℕ → ℕ) (μ : ℕ → ℝ) (c : (i : ℕ) → Fin (s.params i).n → ℝ),
      ClipSummary s K (ShortWidth s δ₀ K) M L μ c

/-- The statement of Theorem X1. It is `Window.Stmt_X1` with the numeral `2` written
`1 + 1`, so that the elaborated term does not depend on the surrounding file. -/
def TheoremX1 (c₁ δ₀ : ℝ) : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ), s.Base → s.Maximum → PureWidths s K →
    RelClose s K → AssumptionA s K c₁ →
    let b i := Split.pure (s.params i) (K i)
    let short := ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ShortWidth s δ₀ K i ≤ (K i : ℝ) ^ (1 / (1 + 1) - ρ)
    ((∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ (b i).ell * (b i).P) ∨ short) →
    (¬ Tendsto (fun i => (b i).α / (b i).β) atTop (𝓝 1) → short) →
    s.EventuallyBlock

theorem theoremX1_iff (c₁ δ₀ : ℝ) : TheoremX1 c₁ δ₀ ↔ Stmt_X1 c₁ δ₀ := by
  unfold TheoremX1 Stmt_X1
  rw [one_add_one_eq_two]

/-- **Theorem X1** from Summary 27.2. -/
theorem theorem_X1_of_summary {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hSum : Summary_27_2 c₁ δ₀) : TheoremX1 c₁ δ₀ := by
  intro s K₀ hs hmax hP₀ hClose₀ hA₀ b short hcase hslope
  obtain ⟨K, hP, hClose, hratio, hdiff, hle, hMin⟩ :=
    minimal_width c₁ δ₀ hc₁ hδ s K₀ hs hmax hP₀ hA₀ hClose₀
  obtain ⟨M, L, μ, c, h⟩ := hSum s K₀ K hs hmax hP₀ hClose₀ hA₀ hcase hslope hP hClose hratio
    hdiff hle hMin
  have hA : AssumptionA s K (c₁ / 4) := by
    refine width_move_assumption hc₁ hs hP₀ hP hA₀ fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hratio ε hε, hA₀.1.eventually_ge_atTop 1] with i h h₁
    have hK : (0 : ℝ) < K₀ i := by exact_mod_cast h₁
    rw [Real.dist_eq, div_sub_one hK.ne', abs_div, div_lt_iff₀ (abs_pos.mpr hK.ne')] at h
    exact h.le
  have hc₁' : 0 < c₁ / 4 := by positivity
  have hSH := short_width_scale_small hs hP hc₁' hδ.1 hA rank_ratios hClose
  have hS (i : ℕ) : 1 ≤ ShortWidth s δ₀ K i := by
    have := (transition_spec (Split.pure (s.params i) (K i)) (s.family i) hδ.1.le).1
    unfold ShortWidth
    exact_mod_cast this
  exact block_of_rounded hs hc₁' hδ.1 hP hA hClose hMin h.toLinearCutoff
    (lemma_28_1 hs hc₁' hP hA hS hSH h)

/-- **Lemma 29.2, last sentence.** At a width as in 29.2, a score of scale `S < P^(99/100)`
forces an eventual block, by Theorem X1. -/
theorem block_of_small_scale_of_X1 {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hX : TheoremX1 (1 / 3) δ)
    {s : Sequence} (hs : s.Base) (hMax : s.Maximum) (hCase : LocationCase s)
    (hDiff : s.Diffuse) {K : ℕ → ℕ} (hLoc : LocationWidths s K) (hClose : RelClose s K)
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (hq : PrecisionBound s K q)
    (hSmall : ∀ᶠ i in atTop,
      (q i).scale < (Split.pure (s.params i) (K i)).P ^ (99 / 100 : ℝ)) :
    s.EventuallyBlock := by
  have hShort := diffuse_power_saving hδ.1 s hs hMax hCase hDiff K hLoc q hq hSmall
  exact (theoremX1_iff _ _).mp hX s K hs hMax hLoc.1 hClose (location_width_assumptionA hs hCase hLoc le_rfl)
    (Or.inr hShort) fun _ => hShort

end WindowShort
