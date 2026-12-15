module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union

@[expose] public section

/-! Lee, arXiv:2611.17197, Question 9.2. Vertices outside V play no role. -/

namespace Lee
open Finset Real Filter

variable {α : Type} [DecidableEq α]

structure Regular (V : Finset α) (H : Finset (Finset α)) (k d : ℕ) : Prop where
  edges : ∀ e ∈ H, e ⊆ V
  uniform : ∀ e ∈ H, e.card = k
  linear : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1
  degree : ∀ v ∈ V, (H.filter fun e => v ∈ e).card = d

noncomputable def matchings (H : Finset (Finset α)) : Finset (Finset (Finset α)) := by
  classical
  exact H.powerset.filter fun M => (M : Set (Finset α)).Pairwise Disjoint

noncomputable def Z (H : Finset (Finset α)) (z : ℝ) :=
  ∑ M ∈ matchings H, z ^ M.card

noncomputable def mean (V : Finset α) (H : Finset (Finset α)) : ℝ :=
  (∑ M ∈ matchings H, ((V \ M.biUnion id).card : ℝ)) / (matchings H).card

noncomputable def scale (k d : ℕ) : ℝ := (d : ℝ) ^ (-(1 : ℝ) / k)

noncomputable def error (k d : ℕ) : ℝ :=
  if k = 3 then (d : ℝ) ^ (-(1 : ℝ) / 2) * log d ^ 2
  else (d : ℝ) ^ (-(1 : ℝ) / (k - 1 : ℝ))

noncomputable def pressure (k d : ℕ) (z : ℝ) :=
  (log (z * d) - k + 1) / k + (z * d) ^ (-(1 : ℝ) / k)

def CountBound (k : ℕ) (lo hi : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ {α : Type} [DecidableEq α]
    (V : Finset α) (H : Finset (Finset α)), Regular V H k d →
    ∀ z ∈ Set.Icc lo hi, |log (Z H z) - V.card * pressure k d z| ≤
      C * V.card * error k d

def VacancyBound (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ {α : Type} [DecidableEq α]
    (V : Finset α) (H : Finset (Finset α)), Regular V H k d →
    |mean V H - V.card * scale k d| ≤
      C * √(error k d / scale k d) * (V.card * scale k d)

def Question92 (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ {α : Type} [DecidableEq α]
    (V : Finset α) (H : Finset (Finset α)), Regular V H k d →
    |mean V H - V.card * scale k d| ≤ ε * (V.card * scale k d)

end Lee

namespace Lee
open Filter

/-- Two-sided quantitative estimate for the logarithm of the partition function. -/
theorem weighted_count {k : ℕ} (hk : 3 ≤ k) {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) :
    CountBound k lo hi := by
  sorry

/-- The count error is little-oh of the vacancy scale, uniformly in the order. -/
theorem weighted_asymptotic {k : ℕ} (hk : 3 ≤ k) {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {α : Type} [DecidableEq α]
      (V : Finset α) (H : Finset (Finset α)), Regular V H k d →
      ∀ z ∈ Set.Icc lo hi, |Real.log (Z H z) - V.card * pressure k d z| ≤
        ε * (V.card * scale k d) := by
  sorry

/-- Relative mean error at most a constant times the square root of the
ratio of the weighted count error scale to the vacancy scale. -/
theorem mean_quantitative {k : ℕ} (hk : 3 ≤ k) : VacancyBound k := by
  sorry

/-- An affirmative answer to Question 9.2 with no restriction on the order. -/
theorem question_9_2 {k : ℕ} (hk : 3 ≤ k) : Question92 k := by
  sorry

/-- Closed forms of the relative error for the two ranges of uniformity. -/
theorem mean_rate {k : ℕ} (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ {α : Type} [DecidableEq α]
      (V : Finset α) (H : Finset (Finset α)), Regular V H k d →
      |mean V H - V.card * scale k d| ≤ C *
        (if k = 3 then (d : ℝ)^(-1/12 : ℝ) * Real.log d
         else (d : ℝ)^(-1/(2*k*(k-1 : ℝ)))) * (V.card * scale k d) := by
  sorry

end Lee
