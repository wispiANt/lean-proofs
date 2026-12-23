module

public import AbelianSquares.Growth
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! The refutation of Hypothesis 7.1 (abelian clause) and of Conjecture 28. -/

namespace AbelianSquares
open Filter Asymptotics Real

/-- The abelian clause of Hypothesis 7.1, with constants that may depend on `σ`. -/
def AbelianClause : Prop :=
  ∀ σ : ℕ, 2 ≤ σ → (fun n : ℕ => (SQ n σ : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)

/-- The abelian clause of Hypothesis 7.1 as printed, with constants independent of `σ`. -/
def AbelianClauseUniform : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ σ : ℕ, 2 ≤ σ → ∀ n : ℕ, n₀ ≤ n →
    c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ SQ n σ ∧ (SQ n σ : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)

/-- Conjecture 28 of arXiv:1701.00948 for one alphabet of size `σ`: every word of length `n`
contains at most `O(n√n)` inequivalent abelian squares. -/
def Conjecture28 (σ : ℕ) : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ w : List (Fin σ), n₀ ≤ w.length →
    (numSquares w : ℝ) ≤ C * (w.length * √(w.length : ℝ))

/-- No constant works, even for large `n` only. -/
lemma not_eventually_le {σ : ℕ} (hσ : 2 ≤ σ) (C : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop, (SQ n σ : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) := by
  intro h
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, h2, h3, h4, h5⟩ := (h.and ((eventually_SQ hσ eight_fifths_lt).and
    ((h1.eventually_gt_atTop C).and (eventually_ge_atTop 1)))).exists
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  have h6 : (n : ℝ) ^ (8 / 5 : ℝ) = (n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← rpow_add hn]; norm_num
  have h7 : (0 : ℝ) < (n : ℝ) ^ (3 / 2 : ℝ) := rpow_pos_of_pos hn _
  rw [h6] at h3
  nlinarith [mul_lt_mul_of_pos_right h4 h7]

theorem not_isBigO' {σ : ℕ} (hσ : 2 ≤ σ) :
    ¬ (fun n : ℕ => (SQ n σ : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  refine not_eventually_le hσ C ?_
  filter_upwards [hC] with n hn
  rwa [norm_of_nonneg (Nat.cast_nonneg _), norm_of_nonneg (by positivity)] at hn

theorem abelianClause_false' : ¬ AbelianClause := fun h => not_isBigO' le_rfl (h 2 le_rfl).isBigO

theorem abelianClauseUniform_false' : ¬ AbelianClauseUniform := by
  rintro ⟨c, C, -, -, n₀, h⟩
  refine not_eventually_le (le_refl 2) C ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact (h 2 le_rfl n hn).2

theorem conjecture28_false' {σ : ℕ} (hσ : 2 ≤ σ) : ¬ Conjecture28 σ := by
  rintro ⟨C, n₀, h⟩
  refine not_eventually_le hσ C ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  obtain ⟨w, hw, e⟩ := SQ_attained n (by omega : 1 ≤ σ)
  have h1 := h w (by omega)
  rw [e, hw] at h1
  have : (n : ℝ) ^ (3 / 2 : ℝ) = n * √(n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp
    · have hp' : (0 : ℝ) < n := by exact_mod_cast hp
      rw [sqrt_eq_rpow, ← rpow_one_add' hp'.le (by norm_num)]; norm_num
  rwa [this]

end AbelianSquares
