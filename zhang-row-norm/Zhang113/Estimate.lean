module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The scalar estimate in §3 of `informal-proof.md`, on an arbitrary finite probability space. -/

open Finset
namespace Zhang113

variable {S : Type} [Fintype S]

/-- For α, β, τ > 0, average α(1+φ)(τ−T) + β(1−φ)(τ+T), positive for |φ| < 1 and |T| ≤ τ. -/
lemma average_pos {q φ T : S → ℝ} {τ α β : ℝ} (hq : ∀ s, 0 ≤ q s) (hu : ∑ s, q s = 1)
    (hφ : ∀ s, |φ s| < 1) (hT : ∀ s, |T s| ≤ τ) (hτ : 0 < τ) (ha : 0 < α) (hb : 0 < β) :
    (α + β) * ∑ s, q s * (φ s * T s) <
      α * (τ * (1 + ∑ s, q s * φ s) - ∑ s, q s * T s) +
      β * (τ * (1 - ∑ s, q s * φ s) + ∑ s, q s * T s) := by
  let f := fun s ↦ α * ((1 + φ s) * (τ - T s)) + β * ((1 - φ s) * (τ + T s))
  have hf (s) : 0 < f s := by
    obtain ⟨p₁, p₂⟩ := abs_lt.mp (hφ s)
    obtain ⟨t₁, t₂⟩ := abs_le.mp (hT s)
    have hp : 0 < 1 + φ s := by linarith
    have hm : 0 < 1 - φ s := by linarith
    have h₁ : 0 ≤ α * ((1 + φ s) * (τ - T s)) :=
      mul_nonneg ha.le (mul_nonneg hp.le (by linarith))
    have h₂ : 0 ≤ β * ((1 - φ s) * (τ + T s)) :=
      mul_nonneg hb.le (mul_nonneg hm.le (by linarith))
    rcases t₂.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (mul_pos hp (by linarith))) h₂
    · exact add_pos_of_nonneg_of_pos h₁ (mul_pos hb (mul_pos hm (by linarith)))
  have hex : ∃ s, 0 < q s := by
    by_contra! h
    exact one_pos.not_ge (hu ▸ sum_nonpos (s := univ) (fun s _ ↦ h s) : (1 : ℝ) ≤ 0)
  obtain ⟨s, hs⟩ := hex
  have h := sum_pos' (s := univ) (fun t _ ↦ mul_nonneg (hq t) (hf t).le)
    ⟨s, mem_univ _, mul_pos hs (hf s)⟩
  have e : ∑ s, q s * f s = (α + β) * τ * ∑ s, q s + (α - β) * τ * ∑ s, q s * φ s
      - (α - β) * ∑ s, q s * T s - (α + β) * ∑ s, q s * (φ s * T s) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ ↦ by unfold f; ring
  rw [e, hu] at h
  linarith

/-- The column bound. Here `μ` is the weight of the chosen column, `d` its mass, `a` its
diagonal entry, `N` the weighted energy off the diagonal and `y` the mean of `T`. -/
lemma column_estimate {q φ T : S → ℝ} {μ d a N : ℝ}
    (hq : ∀ s, 0 ≤ q s) (hu : ∑ s, q s = 1) (hφ : ∀ s, |φ s| < 1)
    (hμ : 0 < μ) (hμ' : μ ≤ 1 / 2) (hd : 0 < d) (ha : |a| < 1) (hN : 0 ≤ N)
    (hT : ∀ s, T s ^ 2 ≤ (1 - μ) * N)
    (e₁ : d * ∑ s, q s * φ s = d * a - 1 / μ * ∑ s, q s * T s)
    (e₂ : d * ∑ s, q s * (φ s * T s) = N + d * a * ∑ s, q s * T s) :
    N + μ * (d * a) ^ 2 < (1 - μ) * d ^ 2 := by
  have ha2 : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).mpr ha
  have hd2 : 0 < d ^ 2 := by positivity
  rcases hN.eq_or_lt with h0 | h0
  · rw [← h0]
    nlinarith [mul_pos (mul_pos hμ hd2) (sub_pos.mpr ha2)]
  obtain ⟨a₁, a₂⟩ := abs_lt.mp ha
  have hk : 0 < 1 - μ := by linarith
  set τ := Real.sqrt ((1 - μ) * N) with hτd
  have hτ : 0 < τ := Real.sqrt_pos.mpr (mul_pos hk h0)
  have hτ2 : τ ^ 2 = (1 - μ) * N := Real.sq_sqrt (mul_pos hk h0).le
  have hα : 0 < τ + μ * d * (1 - a) := add_pos hτ (mul_pos (mul_pos hμ hd) (by linarith))
  have hβ : 0 < τ + μ * d * (1 + a) := add_pos hτ (mul_pos (mul_pos hμ hd) (by linarith))
  have h := average_pos hq hu hφ (fun s ↦ Real.abs_le_sqrt (hT s)) hτ hα hβ
  rw [← hτd] at h
  generalize (∑ s, q s * φ s) = e at *
  generalize (∑ s, q s * T s) = y at *
  generalize (∑ s, q s * (φ s * T s)) = M at *
  -- Eliminating the two means leaves a quadratic inequality in `τ`.
  have key : (τ - (1 - μ) * d) * (τ + μ * d) + a ^ 2 * μ * (1 - μ) * d ^ 2 < 0 := by
    have e₁' : μ * d * e = μ * d * a - y := by field_simp at e₁ ⊢; linarith
    have e₂' : (1 - μ) * d * M = τ ^ 2 + (1 - μ) * d * a * y := by
      rw [hτ2]; linear_combination (1 - μ) * e₂
    have h' := mul_pos (mul_pos hk hd) (sub_pos.mpr h)
    have eq : (1 - μ) * d * ((τ + μ * d * (1 - a)) * (τ * (1 + e) - y) +
        (τ + μ * d * (1 + a)) * (τ * (1 - e) + y) -
        (τ + μ * d * (1 - a) + (τ + μ * d * (1 + a))) * M) =
        2 * τ * -((τ - (1 - μ) * d) * (τ + μ * d) + a ^ 2 * μ * (1 - μ) * d ^ 2) := by
      linear_combination (-2 * a * τ * (1 - μ) * d) * e₁' -
        (τ + μ * d * (1 - a) + (τ + μ * d * (1 + a))) * e₂'
    rw [eq] at h'
    exact neg_pos.mp (pos_of_mul_pos_right h' (by positivity))
  have hlt : τ < (1 - μ) * d := by
    by_contra! h
    have : 0 ≤ (τ - (1 - μ) * d) * (τ + μ * d) := mul_nonneg (by linarith) (by positivity)
    have : 0 ≤ a ^ 2 * μ * (1 - μ) * d ^ 2 := by positivity
    linarith
  have hfin : (1 - μ) * (N + μ * (d * a) ^ 2) < (1 - μ) * ((1 - μ) * d ^ 2) := by
    rw [mul_add, ← hτ2]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - 2 * μ) hd.le) (sub_pos.mpr hlt).le]
  exact lt_of_mul_lt_mul_left hfin hk.le

end Zhang113
