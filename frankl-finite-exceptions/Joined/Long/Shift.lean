module

public import Joined.Long.LongConclusion
public import Joined.Long.TiltGain

@[expose] public section

/-! §§33.1, 33.3 and 33.4. The averaged shift of the linear means as an exact finite
expression in the inclusion probabilities of the designation law, and the two
instances of Proposition 33.3 which §33.4 uses. -/

open Finset Filter Window LastTools WindowTree
open scoped Topology

namespace WindowLong

/-- Prescribed holes, t - z. -/
def holes (a : Parameters) (z : ℕ) : ℕ := a.t - z

/-- Prescribed repeats, t + u - z. -/
def repeats (a : Parameters) (z : ℕ) : ℕ := ((a.t : ℤ) + a.u - z).toNat

/-- The mean over the r rows of the mean of Z at central rank, §25.3(c). A label
`x` has the total inclusion `rK(1 - π x)/(m - h)` inside and
`2 π x + (rg - 2h')(1 - π x)/(N - h')` outside, where `π` are the inclusion
probabilities of the designation law with `h` holes and `h'` repeats. -/
noncomputable def rowMean {a : Parameters} (b : Split a) (z : ℕ) (c π : Fin a.n → ℝ) : ℝ :=
  (1 / (a.r : ℝ)) *
    ((∑ x ∈ initialSegment a.n b.m,
        c x * (a.r * b.K * (1 - π x) / (b.m - holes a z))) +
      ∑ x ∈ (initialSegment a.n b.m)ᶜ,
        c x * (2 * π x + (a.r * b.g - 2 * repeats a z) * (1 - π x) / (b.N - repeats a z)))

/-- Inclusion probabilities of the full design: all designations of each part are
chosen with probability proportional to the product of the weights. -/
noncomputable def fullInclusion {a : Parameters} (b : Split a) (z : ℕ) (w : Fin a.n → ℝ)
    (x : Fin a.n) : ℝ :=
  if x ∈ initialSegment a.n b.m then wincl (initialSegment a.n b.m) w (holes a z) {x}
  else wincl (initialSegment a.n b.m)ᶜ w (repeats a z) {x}

/-- Inclusion probabilities of the marked design: `k` marks on one part are chosen
with product weights. Every other designation is uniform. -/
noncomputable def markedInclusion {a : Parameters} (b : Split a) (z k : ℕ) (inside : Bool)
    (w : Fin a.n → ℝ) (x : Fin a.n) : ℝ :=
  let I := initialSegment a.n b.m
  if x ∈ I then
    if inside then wincl I w k {x} +
      (1 - wincl I w k {x}) * (((holes a z : ℝ) - k) / (b.m - k))
    else (holes a z : ℝ) / b.m
  else
    if inside then (repeats a z : ℝ) / b.N
    else wincl Iᶜ w k {x} +
      (1 - wincl Iᶜ w k {x}) * (((repeats a z : ℝ) - k) / (b.N - k))

/-- All hypotheses of Theorem X2 for a sequence of counterexamples. -/
def LongCounterexample (δ₀ : ℝ) (s : Sequence) (K : ℕ → ℕ)
    (q : (i : ℕ) → PrecisionScore (s.params i).n) : Prop :=
  s.Base ∧ s.Maximum ∧ LocationCase s ∧ s.Diffuse ∧ LocationWidths s K ∧ RelClose s K ∧
    PrecisionBound s K q ∧ MinimalWidth s δ₀ K ∧ LongScale s K q ∧
    ∀ i, ¬ IsBlock (s.params i) (s.family i)

/-- α S², the quantity on which §33.4 distinguishes cases. -/
noncomputable def slopeCost (s : Sequence) (K : ℕ → ℕ)
    (q : (i : ℕ) → PrecisionScore (s.params i).n) (i : ℕ) : ℝ :=
  (Split.pure (s.params i) (K i)).α * (q i).scale^2

/-- Proposition 33.3 for the full tilt, `αS² ≥ c`. The number `z` is the paper's
`⌊Jr/q⌋ + 1` for a fixed large tree parameter. -/
def Stmt_33_3_full (δ₀ : ℝ) : Prop :=
  ∀ s K q, LongCounterexample δ₀ s K q →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ slopeCost s K q i) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ η : ℝ, 0 < η → ∃ z : ℕ → ℕ, ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      (z i : ℝ) ≤ η * (s.params i).r ∧
      rowMean b (z i) (q i).coeff (fullInclusion b (z i)
        fun x => 1 - fullTilt ε (signedCoeff b.m (q i).coeff x)) ≤
        slopeCost s K q i + η * (1 + slopeCost s K q i)

/-- Proposition 33.3 for the marked tilt of either part, `αS² → 0`. -/
def Stmt_33_3_marked (δ₀ : ℝ) : Prop :=
  ∀ s K q, LongCounterexample δ₀ s K q → Tendsto (slopeCost s K q) atTop (𝓝 0) →
    ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1/1000 → ∀ inside : Bool, ∀ η : ℝ, 0 < η →
    ∃ z : ℕ → ℕ, ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      (z i : ℝ) ≤ η * (s.params i).r ∧
      rowMean b (z i) (q i).coeff (markedInclusion b (z i) ⌊ε₀ * (s.params i).r⌋₊ inside
        fun x => 1 + 1 / (q i).scale^2 * (if inside then (b.K : ℝ) else b.g) *
          adverse (signedCoeff b.m (q i).coeff x)) ≤
        slopeCost s K q i + η * (1 + slopeCost s K q i)

/-- Lemma 33.5, in the case `αS² → 0`. -/
def Stmt_33_5 (δ₀ : ℝ) : Prop :=
  ∀ s K q, LongCounterexample δ₀ s K q → Tendsto (slopeCost s K q) atTop (𝓝 0) →
    LittleO (fun i => ∑ x, ((q i).coeff x - round ((q i).coeff x))^2)
      (fun i => (s.params i).r * (q i).scale^2)

theorem row_mean_eq {a : Parameters} (b : Split a) (z : ℕ) (c π : Fin a.n → ℝ)
    (h₁ : ∑ x ∈ initialSegment a.n b.m, c x = 0)
    (h₂ : ∑ x ∈ (initialSegment a.n b.m)ᶜ, c x = 0)
    (hsize : (a.r : ℝ) * b.g - 2 * repeats a z = b.N - repeats a z + z)
    (hN : (b.N : ℝ) - repeats a z ≠ 0) :
    rowMean b z c π =
      (a.r * b.K / (b.m - holes a z)) / a.r *
          (∑ x ∈ initialSegment a.n b.m, -signedCoeff b.m c x * π x) +
        (1 - z / (b.N - repeats a z)) / a.r *
          (∑ x ∈ (initialSegment a.n b.m)ᶜ, -signedCoeff b.m c x * π x) := by
  set u := (a.r : ℝ) * b.K / (b.m - holes a z)
  set v := (z : ℝ) / (b.N - repeats a z) with hv
  have e₁ : ∑ x ∈ initialSegment a.n b.m, c x * (a.r * b.K * (1 - π x) / (b.m - holes a z)) =
      u * ∑ x ∈ initialSegment a.n b.m, -signedCoeff b.m c x * π x := by
    have : ∀ x ∈ initialSegment a.n b.m, c x * (a.r * b.K * (1 - π x) / (b.m - holes a z)) =
        u * c x + u * (-signedCoeff b.m c x * π x) := by
      intro x hx
      have : signedCoeff b.m c x = c x := ite_eq_left (mem_filter.mp hx).2
      rw [this]; ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, h₁]; ring
  have hq : ((a.r : ℝ) * b.g - 2 * repeats a z) / (b.N - repeats a z) = 1 + v := by
    rw [hsize, hv]; field_simp
  have e₂ : ∑ x ∈ (initialSegment a.n b.m)ᶜ,
      c x * (2 * π x + (a.r * b.g - 2 * repeats a z) * (1 - π x) / (b.N - repeats a z)) =
      (1 - v) * ∑ x ∈ (initialSegment a.n b.m)ᶜ, -signedCoeff b.m c x * π x := by
    have : ∀ x ∈ (initialSegment a.n b.m)ᶜ,
        c x * (2 * π x + (a.r * b.g - 2 * repeats a z) * (1 - π x) / (b.N - repeats a z)) =
        (1 + v) * c x + (1 - v) * (-signedCoeff b.m c x * π x) := by
      intro x hx
      have hx' : ¬ x.val < b.m := fun h => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _, h⟩)
      have : signedCoeff b.m c x = -c x := ite_eq_right hx'
      rw [this, mul_div_right_comm, hq]; ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, h₂]; ring
  unfold rowMean
  rw [e₁, e₂]; ring

end WindowLong
