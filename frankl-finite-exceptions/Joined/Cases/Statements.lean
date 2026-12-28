module

public import Joined.Short.CaseSplit

@[expose] public section

/-! The two remaining cases of Summary 27.2, stated for every sequence, so that they apply
to subsequences: `SlopeCase` (`ℓP ≥ c`, `s → ∞`) and `BoundedCase` (`s` bounded), both as
defined in `Short.CaseSplit`. The conclusion is every field of `ClipEstimates` except `designation`. -/

open Finset Filter Window WindowRanks WindowShort
open scoped Topology BigOperators

namespace WindowCases

/-- `ClipEstimates` without its field `designation`. The other fields are copied. -/
structure ClipCore (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (M L : ℕ → ℕ) (μ : ℕ → ℝ)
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

/-- The missing field, with its exact statement, completes `ClipEstimates`. -/
theorem ClipCore.estimates {s : Sequence} {K : ℕ → ℕ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
    {c : (i : ℕ) → Fin (s.params i).n → ℝ} (h : ClipCore s K S M L μ c)
    (hd : DesignationBound s K S μ c) : ClipEstimates s K S M L μ c :=
  ⟨h.pos, h.clip, h.wide, h.scale, h.slope, h.projected, h.twelfth, h.curvature, h.error,
    h.gain_small, h.mean, h.mean_lower, hd⟩

/-- The shape of the clip of §26: `M = 4 q L` with even `q → ∞`, and the rejection at the
upper end. This is extra information for the designations. -/
def ClipShape (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (M L q : ℕ → ℕ) : Prop :=
  Tendsto q atTop atTop ∧ (∀ᶠ i in atTop, Even (q i) ∧ M i = 4 * q i * L i) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      (L i : ℝ) * b.reject (s.family i) (L i) ≤ C * budgetTwo b (S i)

/-- The conclusion common to both cases. -/
def HasClip (s : Sequence) (K : ℕ → ℕ) (δ₀ : ℝ) : Prop :=
  ∃ (M L q : ℕ → ℕ) (μ : ℕ → ℝ) (c : (i : ℕ) → Fin (s.params i).n → ℝ),
    ClipCore s K (ShortWidth s δ₀ K) M L μ c ∧ ClipShape s K (ShortWidth s δ₀ K) M L q

/-- One case of Summary 27.2 without the designations. `Case` is `BoundedCase δ₀` or
`SlopeCase δ₀` of `Short.CaseSplit`. -/
def CoreEstimates (c₁ δ₀ : ℝ) (Case : Sequence → (ℕ → ℕ) → Prop) : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ → Case s K → HasClip s K δ₀

/-- `𝖡₁ = 1 + H s²`. -/
noncomputable def budgetOne {a : Parameters} (b : Split a) (S : ℝ) : ℝ := 1 + b.H * S^2

/-- The length `L = ⌈s 𝖠₁^(1/50)⌉` of the growing clip of 26.2. -/
noncomputable def clipLength (s : Sequence) (K : ℕ → ℕ) (δ₀ : ℝ) (i : ℕ) : ℕ :=
  let S := ShortWidth s δ₀ K i
  ⌈S * (S / budgetOne (Split.pure (s.params i) (K i)) S)^(1/50 : ℝ)⌉₊

/-- The bound of `DesignationBound` at one index, for one `z`, `D` and `ε`. -/
def TiltBound {a : Parameters} (b : Split a) (S μ : ℝ) (c : Fin a.n → ℝ) (z : ℕ) (D ε : ℝ) :
    Prop :=
  let P := initialSegment a.n b.m
  let τ := D * budgetTwo b S / S
  ∀ (w : Fin a.n → ℝ) (N₁ N₂ : ℕ),
    (N₁ = a.t - z ∨ 500 * N₁ ≤ a.r) → (N₂ = a.t + a.u.toNat - z ∨ 500 * N₂ ≤ a.r) →
    PartTilt P a.r w N₁ D τ → PartTilt Pᶜ a.r w N₂ D τ →
    μ - (∑ x, signedCoeff b.m c x * partInclusion b w N₁ N₂ x) / a.r ≤ ε * budgetTwo b S

/-- The tilted mean bound on the clip `(-4qL, L]`, with the root offset `z = 8r/q + 1` of 25.2
at `J = 8`. -/
def FixedTilt (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (q L : ℕ) (D ε : ℝ) (i : ℕ) : Prop :=
  ∀ (μ : ℝ) (c : Fin (s.params i).n → ℝ),
    (familyTests (Split.pure (s.params i) (K i)) (s.family i) (4*q*L) L).Projected μ c →
      TiltBound (Split.pure (s.params i) (K i)) (S i) μ c (8 * (s.params i).r / q + 1) D ε


def SlopeDesignations (c₁ δ₀ : ℝ) : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ → SlopeCase δ₀ s K →
    ∀ D : ℝ, 1 ≤ D → ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → Even q →
      ∀ᶠ i in atTop, FixedTilt s K (ShortWidth s δ₀ K) q (clipLength s K δ₀ i) D ε i

/-- The designations in case (b), for each fixed `q` and `L`, `L` large depending on `q`. -/
def BoundedDesignations (c₁ δ₀ : ℝ) : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ → BoundedCase δ₀ s K →
    ∀ D : ℝ, 1 ≤ D → ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → Even q →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ᶠ i in atTop, FixedTilt s K (ShortWidth s δ₀ K) q L D ε i

end WindowCases
