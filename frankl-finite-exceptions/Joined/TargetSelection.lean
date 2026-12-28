module

public import Joined.RankStatements

@[expose] public section

open Finset

namespace WindowRanks

/-- Select a realization satisfying both target-loss and complement-density
budgets. Positivity locates it on the support of the actual joint law. -/
theorem choose_target_realization {Ω : Type*} (S : Finset Ω) (w b d : Ω → ℝ)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hw₁ : ∑ x ∈ S, w x = 1)
    (hb : ∀ x ∈ S, 0 ≤ b x) (hd : ∀ x ∈ S, 0 ≤ d x)
    (hbudget : (∑ x ∈ S, w x * b x) / A + (∑ x ∈ S, w x * d x) / B < 1) :
    ∃ x ∈ S, 0 < w x ∧ b x ≤ A ∧ d x ≤ B := by
  classical
  by_contra! hnone
  have hpoint (x : Ω) (hx : x ∈ S) : w x ≤ w x * (b x / A + d x / B) := by
    rcases (hw x hx).eq_or_lt with hz | hz
    · simp [← hz]
    have H : 1 ≤ b x / A + d x / B := by
      rcases le_or_gt (b x) A with hba | hba
      · have hdb := hnone x hx hz hba
        have h : 1 ≤ d x / B := (le_div_iff₀ hB).mpr (by simpa using hdb.le)
        exact le_add_of_nonneg_of_le (div_nonneg (hb x hx) hA.le) h
      · have h : 1 ≤ b x / A := (le_div_iff₀ hA).mpr (by simpa using hba.le)
        exact le_add_of_le_of_nonneg h (div_nonneg (hd x hx) hB.le)
    exact (mul_one (w x)).symm.trans_le (mul_le_mul_of_nonneg_left H hz.le)
  have hsum := sum_le_sum hpoint
  simp_rw [mul_add, ← mul_div_assoc, sum_add_distrib, ← sum_div] at hsum
  linarith only [hsum, hbudget, hw₁]

/-- Specialization to the two fivefold allowances of the short target
argument, allowing the reference missing density to be exactly zero. -/
theorem choose_short_targets {Ω : Type*} (S : Finset Ω) (w loss missing : Ω → ℝ)
    (r τ : ℝ) (hr : 0 < r) (hτ : 0 < τ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hw₁ : ∑ x ∈ S, w x = 1)
    (hl : ∀ x ∈ S, 0 ≤ loss x) (hm : ∀ x ∈ S, 0 ≤ missing x)
    (hLoss : ∑ x ∈ S, w x * loss x ≤ r / 10000)
    (hMissing : ∑ x ∈ S, w x * missing x ≤ τ) :
    ∃ x ∈ S, 0 < w x ∧ loss x ≤ r / 2000 ∧ missing x ≤ 5 * τ := by
  apply choose_target_realization S w loss missing (r / 2000) (5 * τ)
    (by positivity) (by positivity) hw hw₁ hl hm
  have h₁ : (∑ x ∈ S, w x * loss x) / (r / 2000) ≤ (1 : ℝ) / 5 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hLoss]
  have h₂ : (∑ x ∈ S, w x * missing x) / (5 * τ) ≤ (1 : ℝ) / 5 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hMissing]
  linarith only [h₁,h₂]

end WindowRanks
