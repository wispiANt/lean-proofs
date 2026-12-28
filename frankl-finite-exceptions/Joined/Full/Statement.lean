module

public import Joined.Short.X1Estimates

@[expose] public section

/-! The field `designation` of `ClipEstimates` from the other fields: the statement. -/

open Finset Filter Window WindowRanks WindowShort
open scoped Topology BigOperators

namespace WindowFull

variable {s : Sequence} {K : ℕ → ℕ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

/-- The fields of `WindowShort.ClipEstimates` except `designation`, unchanged. -/
structure ClipFields (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (M L : ℕ → ℕ) (μ : ℕ → ℝ)
    (c : (i : ℕ) → Fin (s.params i).n → ℝ) : Prop where
  pos : ∀ i, 1 ≤ M i
  clip : ∀ᶠ i in atTop, L i ≤ M i
  wide : ∀ B : ℝ, ∀ᶠ i in atTop, B * S i < L i
  scale : LittleO (fun i => (M i : ℝ)) fun i => (Split.pure (s.params i) (K i)).P
  slope : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0)
  projected : (cutoffSequence s K M L μ c).Projected
  twelfth : ∃ F : ℝ, 0 < F ∧ ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    expectation (univ : Finset (ChainOrders b)) (fun o =>
      |(familyCutoff b (s.family i) (M i) (L i) o : ℝ)|^12) ≤ F * (S i)^12
  curvature : Tendsto (fun i => (M i : ℝ)^2 / K i) atTop (𝓝 0)
  error : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    M i * ((cutoffSequence s K M L μ c).gain i + (M i : ℝ)^2 / K i) ≤ ε * (S i)^2
  gain_small : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    (Split.pure (s.params i) (K i)).α * (S i)^2 ≤ δ → (cutoffSequence s K M L μ c).gain i ≤ ε
  mean : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, |μ i| ≤ ε * S i
  mean_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    0 ≤ μ i + b.α * expectation (univ : Finset (ChainOrders b)) (fun o =>
      (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) + ε * budgetTwo b (S i)

theorem ClipFields.estimates (h : ClipFields s K S M L μ c)
    (hd : DesignationBound s K S μ c) : ClipEstimates s K S M L μ c where
  pos := h.pos
  clip := h.clip
  wide := h.wide
  scale := h.scale
  slope := h.slope
  projected := h.projected
  twelfth := h.twelfth
  curvature := h.curvature
  error := h.error
  gain_small := h.gain_small
  mean := h.mean
  mean_lower := h.mean_lower
  designation := hd

/-- `L d_L = O(𝖡₂)`, where `d_L` is the missing density at offset `-L`. -/
def RejectionBudget (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (L : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    (L i : ℝ) * b.reject (s.family i) (L i) ≤ C * budgetTwo b (S i)

/-- 25.3(b) and the last sentence of 27.2: the designation bound from the other fields,
`L d_L = O(𝖡₂)` and a clip whose bottom is far below `-L` (`M = 4 q L` with `q → ∞`). -/
def Stmt_designation (c₁ : ℝ) : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (M L : ℕ → ℕ) (μ : ℕ → ℝ)
    (c : (i : ℕ) → Fin (s.params i).n → ℝ),
    s.Base → PureWidths s K → AssumptionA s K c₁ → (∀ i, 1 ≤ S i) →
    Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0) →
    ClipFields s K S M L μ c →
    Tendsto (fun i => (M i : ℝ) / L i) atTop atTop →
    RejectionBudget s K S L →
    DesignationBound s K S μ c

end WindowFull
