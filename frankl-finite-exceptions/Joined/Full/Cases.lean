module

public import Joined.Cases.Statements
public import Joined.Full.Designation

@[expose] public section

open Finset Filter Window WindowRanks WindowShort WindowCases
open scoped Topology BigOperators

namespace WindowFull

variable {s : Sequence} {K : ℕ → ℕ} {S : ℕ → ℝ} {M L q : ℕ → ℕ} {μ : ℕ → ℝ} {c₁ δ₀ : ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

theorem fields_of_core (h : ClipCore s K S M L μ c) : ClipFields s K S M L μ c :=
  ⟨h.pos, h.clip, h.wide, h.scale, h.slope, h.projected, h.twelfth, h.curvature, h.error,
    h.gain_small, h.mean, h.mean_lower⟩

theorem ratio_of_shape (hS : ∀ i, 1 ≤ S i) (h : ClipCore s K S M L μ c)
    (hq : ClipShape s K S M L q) : Tendsto (fun i => (M i : ℝ) / L i) atTop atTop := by
  have hq' : Tendsto (fun i => (q i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq.1
  refine tendsto_atTop_mono' atTop ?_ hq'
  filter_upwards [hq.2.1, h.wide 1] with i hM hw
  have hL : (0 : ℝ) < L i := by linarith [hS i]
  rw [hM.2, le_div_iff₀ hL]
  push_cast
  have : 0 ≤ (q i : ℝ) * L i := by positivity
  linarith

/-- Every case of Summary 27.2 is complete once the fields other than `designation` are known. -/
theorem case_estimates (hc₁ : 0 < c₁) (hδ₀ : 0 < δ₀)
    (Case : Sequence → (ℕ → ℕ) → Prop) (h : CoreEstimates c₁ δ₀ Case) :
    CaseEstimates c₁ δ₀ Case := by
  intro s K hT hcase
  obtain ⟨M, L, q, μ, c, hC, hq⟩ := h s K hT hcase
  obtain ⟨hs, -, hP, hClose, hA, -⟩ := hT
  have hSH := short_width_scale_small hs hP hc₁ hδ₀ hA rank_ratios hClose
  have hS (i : ℕ) : 1 ≤ ShortWidth s δ₀ K i := by
    have := (transition_spec (Split.pure (s.params i) (K i)) (s.family i) hδ₀.le).1
    unfold ShortWidth
    exact_mod_cast this
  exact ⟨M, L, μ, c, clip_estimates hc₁ hs hP hA hS hSH (fields_of_core hC)
    (ratio_of_shape hS hC hq) hq.2.2⟩

end WindowFull
