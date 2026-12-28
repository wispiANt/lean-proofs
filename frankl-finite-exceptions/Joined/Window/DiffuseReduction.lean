module

public import Joined.Window.FrameReduction
public import Joined.Window.LocationMinimum

@[expose] public section

open Filter
open scoped Topology

namespace Window

theorem locationCase_subseq {s : Sequence} (h : LocationCase s) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : LocationCase (s.subseq φ) := by
  rcases h with ⟨l, hl, hc⟩ | ⟨hl, hz, ho⟩
  · exact Or.inl ⟨l, caseS_subseq hl hφ, hc⟩
  · exact Or.inr ⟨hl.comp hφ.tendsto_atTop, hz.comp hφ.tendsto_atTop,
      fun ε hε => hφ.tendsto_atTop.eventually (ho ε hε)⟩

theorem Sequence.diffuse_subseq {s : Sequence} (h : s.Diffuse) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : (s.subseq φ).Diffuse := by
  obtain ⟨hF, c, hc, hm, hErr⟩ := h
  exact ⟨fun i => hF (φ i), fun i => c (φ i), hφ.tendsto_atTop.eventually hc,
    hm.comp hφ.tendsto_atTop, hErr.comp hφ.tendsto_atTop⟩

theorem LocationWidths.subseq {s : Sequence} {K : ℕ → ℕ} (h : LocationWidths s K)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : LocationWidths (s.subseq φ) (K ∘ φ) :=
  ⟨hφ.tendsto_atTop.eventually h.1, h.2.comp hφ.tendsto_atTop⟩

theorem RelClose.subseq {s : Sequence} {K : ℕ → ℕ} (h : RelClose s K)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : RelClose (s.subseq φ) (K ∘ φ) :=
  fun ε hε => hφ.tendsto_atTop.eventually (h ε hε)

theorem PrecisionBound.subseq {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : PrecisionBound s K q)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    PrecisionBound (s.subseq φ) (K ∘ φ) (fun i => q (φ i)) := by
  obtain ⟨⟨C, hC, hCond⟩, hScale, hErr, hTail⟩ := h
  refine ⟨⟨C, hC, hφ.tendsto_atTop.eventually hCond⟩,
    fun ε hε => hφ.tendsto_atTop.eventually (hScale ε hε), ?_, ?_⟩
  · intro A hA
    obtain ⟨D, hD, h⟩ := hErr A hA
    exact ⟨D, hD, hφ.tendsto_atTop.eventually h⟩
  · intro δ hδ ε hε
    exact hφ.tendsto_atTop.eventually (hTail δ hδ ε hε)

theorem MinimalWidth.subseq {s : Sequence} {K : ℕ → ℕ} {δ₀ : ℝ}
    (h : MinimalWidth s δ₀ K) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MinimalWidth (s.subseq φ) δ₀ (K ∘ φ) := by
  intro ψ hψ C hC K' hPure hMove
  exact h (φ ∘ ψ) (hφ.comp hψ) C hC K' hPure hMove

def DiffuseStartingWidth (δ₀ : ℝ) : Prop :=
  ∀ s : Sequence, s.Base → s.Maximum → LocationCase s → s.Diffuse →
      ∃ K : ℕ → ℕ, LocationWidths s K ∧ Tendsto K atTop atTop ∧
        Tendsto (fun i => ShortWidth s δ₀ K i /
          (Split.pure (s.params i) (K i)).P) atTop (𝓝 0)

def DiffuseShortWidth (c₁ δ₀ : ℝ) : Prop :=
  ∀ s : Sequence, s.Base → s.Maximum → LocationCase s → s.Diffuse →
      ∀ K : ℕ → ℕ, LocationWidths s K → ∀ q : (i : ℕ) → PrecisionScore (s.params i).n,
      PrecisionBound s K q →
      (∀ᶠ i in atTop, (q i).scale < (Split.pure (s.params i) (K i)).P ^ (99/100 : ℝ)) →
      AssumptionA s K c₁ ∧ (∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
        ShortWidth s δ₀ K i ≤ (K i : ℝ) ^ (1/2 - ρ))

/-- The remaining diffuse estimates in §29.2 are the starting scale
and the power saving when the precision score has small variance. -/
theorem reduce_diffuse_to_width_estimates {c₁ δ₀ : ℝ} (hδ : 0 < δ₀)
    (h19 : Stmt_19_1) (h20 : Stmt_20_1) (hX1 : Stmt_X1 c₁ δ₀) (hX2 : Stmt_X2 δ₀)
    (hStart : DiffuseStartingWidth δ₀) (hSmall : DiffuseShortWidth c₁ δ₀) :
    ∀ s : Sequence, s.Base → s.Maximum → LocationCase s → s.Diffuse → s.EventuallyBlock := by
  intro s hs hm hCase hDiff
  obtain ⟨K₀, hLoc, hK₀, hShort⟩ := hStart s hs hm hCase hDiff
  obtain ⟨K, hK, hClose, hMin, _, q, hq⟩ :=
    minimizing_location_width hs hCase hDiff hLoc hK₀ hδ.le hShort h19 h20
  let small i := (q i).scale < (Split.pure (s.params i) (K i)).P ^ (99/100 : ℝ)
  let bad i := ¬ IsBlock (s.params i) (s.family i)
  by_contra hFail
  have hBad : ∃ᶠ i in atTop, bad i := by
    simpa [Filter.Frequently, Sequence.EventuallyBlock, bad] using hFail
  obtain ⟨φ, hφ, hφBad⟩ := extraction_of_frequently_atTop hBad
  by_cases hFreq : ∃ᶠ i in atTop, small (φ i)
  · obtain ⟨ψ, hψ, hψSmall⟩ := extraction_of_frequently_atTop hFreq
    let ξ := φ ∘ ψ
    have hξ := hφ.comp hψ
    let a := s.subseq ξ
    let J := K ∘ ξ
    have ha := Sequence.base_subseq hs hξ
    have haM := Sequence.maximum_subseq hm ξ
    have hJ := LocationWidths.subseq hK hξ
    obtain ⟨hA, hPower⟩ := hSmall a ha haM (locationCase_subseq hCase hξ)
      (Sequence.diffuse_subseq hDiff hξ) J hJ (fun i => q (ξ i)) (PrecisionBound.subseq hq hξ)
      (Eventually.of_forall hψSmall)
    obtain ⟨i, hi⟩ := (hX1 a J ha haM hJ.1 (RelClose.subseq hClose hξ) hA
      (Or.inr hPower) (fun _ => hPower)).exists
    exact hφBad (ψ i) hi
  · have hLarge : ∀ᶠ i in atTop,
      (Split.pure (s.params (φ i)) (K (φ i))).P ^ (99/100 : ℝ) ≤ (q (φ i)).scale := by
      simpa only [Filter.Frequently, not_not, small, not_lt] using hFreq
    obtain ⟨i, hi⟩ := (hX2 (s.subseq φ) (K ∘ φ) (Sequence.base_subseq hs hφ)
      (Sequence.maximum_subseq hm φ) (locationCase_subseq hCase hφ)
      (Sequence.diffuse_subseq hDiff hφ) (LocationWidths.subseq hK hφ)
      (RelClose.subseq hClose hφ) (fun j => q (φ j)) (PrecisionBound.subseq hq hφ)
      (MinimalWidth.subseq hMin hφ) hLarge).exists
    exact hφBad i hi

theorem reduce_W_to_width_estimates
    (hG1 : Stmt_G1) (hG2 : Stmt_G2) (hG3 : Stmt_G3) (hG4 : Stmt_G4)
    (h19 : Stmt_19_1) (h20 : Stmt_20_1)
    {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 3) (hδ : 0 < δ₀)
    (hX1 : Stmt_X1 c₁ δ₀) (hX2 : Stmt_X2 δ₀)
    (hStart : DiffuseStartingWidth δ₀) (hSmall : DiffuseShortWidth c₁ δ₀) : Stmt_W :=
  reduce_W_to_diffuse hG1 hG2 hG3 hG4 hc₁ hc₁' hδ hX1
    (reduce_diffuse_to_width_estimates hδ h19 h20 hX1 hX2 hStart hSmall)

end Window
