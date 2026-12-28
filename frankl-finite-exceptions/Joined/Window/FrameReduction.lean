module

public import Joined.Window.CaseE
public import Joined.Window.CaseEShort
public import Joined.Window.Deduction
public import Joined.Window.RankCentral
public import Joined.Window.WidthDeduction

@[expose] public section

open Filter
open scoped Topology

namespace Window

theorem penalized_width_of_change (hChange : Stmt_21_2) : Stmt_22_2 :=
  penalized_width rank_ratios hChange

theorem caseE_subseq {s : Sequence} (hE : CaseE s) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : CaseE (s.subseq φ) := by
  refine ⟨hE.1.comp hφ.tendsto_atTop, ?_, ?_⟩
  · obtain ⟨C, hC, hLe⟩ := hE.2.1
    exact ⟨C, hC, hφ.tendsto_atTop.eventually hLe⟩
  · rcases hE.2.2 with ⟨c, hc, h⟩ | ⟨ρ, hρ, h⟩
    · exact Or.inl ⟨c, hc, hφ.tendsto_atTop.eventually h⟩
    · exact Or.inr ⟨ρ, hρ, hφ.tendsto_atTop.eventually h⟩

/-- With the rank estimates, §34 reduces to the vanishing-Z and diffuse branches. -/
theorem reduce_W_to_smallE_and_diffuse
    (hG1 : Stmt_G1) (hG2 : Stmt_G2) (hG3 : Stmt_G3) (hG4 : Stmt_G4)
    {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 3) (hX1 : Stmt_X1 c₁ δ₀)
    (hSmallE : ∀ s : Sequence, s.Base → s.Maximum → CaseE s →
      Tendsto (fun i => (s.params i).Z) atTop (𝓝 0) → s.EventuallyBlock)
    (hDiffuse : ∀ s : Sequence, s.Base → s.Maximum →
      LocationCase s → s.Diffuse → s.EventuallyBlock) : Stmt_W := by
  refine reduce_W_to_cases hG1 hG4
    (fun s hs hm hC => caseC_block hs hm hC hG2 rank_ratios hc₁ hc₁' hX1) ?_ hDiffuse
  intro s hs hm hE
  by_contra hbad
  have hf : ∃ᶠ i in atTop, ¬ IsBlock (s.params i) (s.family i) := by
    simpa [Filter.Frequently, Sequence.EventuallyBlock] using hbad
  obtain ⟨φ, hφ, hFail⟩ := extraction_of_frequently_atTop hf
  let q := s.subseq φ
  have hq : q.Base := Sequence.base_subseq hs hφ
  have hqM : q.Maximum := Sequence.maximum_subseq hm φ
  have hqE : CaseE q := caseE_subseq hE hφ
  rcases tends_zero_or_lower (fun i => (q.params i).Z)
    (Eventually.of_forall fun i => Real.sqrt_nonneg _) with hZero | ⟨c, hc, hLower⟩
  · obtain ⟨i, hi⟩ := (hSmallE q hq hqM hqE hZero).exists
    exact hFail i hi
  · obtain ⟨ψ, hψ, hZ⟩ := extraction_of_frequently_atTop hLower
    obtain ⟨i, hi⟩ := (caseE_largeZ_block (Sequence.base_subseq hq hψ)
      (Sequence.maximum_subseq hqM ψ) (caseE_subseq hqE hψ) hc (Eventually.of_forall hZ)
      hG3 rank_ratios hc₁ hc₁' hX1).exists
    exact hFail (ψ i) hi

/-- The only remaining branch of the §34 deduction is diffuse recovery. -/
theorem reduce_W_to_diffuse
    (hG1 : Stmt_G1) (hG2 : Stmt_G2) (hG3 : Stmt_G3) (hG4 : Stmt_G4)
    {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 3) (hδ : 0 < δ₀)
    (hX1 : Stmt_X1 c₁ δ₀)
    (hDiffuse : ∀ s : Sequence, s.Base → s.Maximum →
      LocationCase s → s.Diffuse → s.EventuallyBlock) : Stmt_W :=
  reduce_W_to_smallE_and_diffuse hG1 hG2 hG3 hG4 hc₁ hc₁' hX1
    (fun _ hs hm hE hZ => caseE_smallZ_block hs hm hE hZ hG3 hc₁ hc₁' hδ hX1) hDiffuse

end Window
