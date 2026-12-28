module

public import Joined.Long.FactorFields
public import Joined.RoundingActualUniformControls
public import Joined.RoundingTraversalEnvelopes

@[expose] public section

/-! One step of a sum of fields with external factors: check (1) of §33.5. The change of a
factor enters through its first and second moments against the fields after the step. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

theorem expect_abs_le {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    |𝔼 x ∈ S, f x| ≤ 𝔼 x ∈ S, |f x| := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- Weighted Cauchy–Schwarz with total weight at most `A`. -/
theorem weighted_sq_le {ι : Type*} (s : Finset ι) (w z : ι → ℝ) {A : ℝ}
    (hw : ∀ ν ∈ s, 0 ≤ w ν) (hA : ∑ ν ∈ s, w ν ≤ A) :
    (∑ ν ∈ s, w ν * z ν)^2 ≤ A * ∑ ν ∈ s, w ν * (z ν)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun ν => Real.sqrt (w ν)) (fun ν => Real.sqrt (w ν) * z ν)
  have h1 : ∑ ν ∈ s, Real.sqrt (w ν) * (Real.sqrt (w ν) * z ν) = ∑ ν ∈ s, w ν * z ν :=
    sum_congr rfl fun ν hν => by rw [← mul_assoc, Real.mul_self_sqrt (hw ν hν)]
  have h2 : ∑ ν ∈ s, (Real.sqrt (w ν))^2 = ∑ ν ∈ s, w ν :=
    sum_congr rfl fun ν hν => Real.sq_sqrt (hw ν hν)
  have h3 : ∑ ν ∈ s, (Real.sqrt (w ν) * z ν)^2 = ∑ ν ∈ s, w ν * (z ν)^2 :=
    sum_congr rfl fun ν hν => by rw [mul_pow, Real.sq_sqrt (hw ν hν)]
  rw [h1, h2, h3] at h
  exact h.trans (mul_le_mul_of_nonneg_right hA
    (sum_nonneg fun ν hν => mul_nonneg (hw ν hν) (sq_nonneg _)))

/-- Mean and mean square of one step of `Σ w g V` when `g` is known before the step. -/
theorem factor_step {Ω ι : Type*} (S : Finset Ω) (s : Finset ι)
    (w : ι → ℝ) (g g' V V' : ι → Ω → ℝ) (γ B Γ d q : ι → ℝ) {A C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ ν ∈ s, 0 ≤ w ν) (hA : ∑ ν ∈ s, w ν ≤ A)
    (hg : ∀ ν ∈ s, ∀ x ∈ S, g ν x = γ ν) (hγ : ∀ ν ∈ s, |γ ν| ≤ C)
    (hd : ∀ ν ∈ s, 𝔼 x ∈ S, |(g' ν x - g ν x) * V' ν x| ≤ d ν)
    (hq : ∀ ν ∈ s, 𝔼 x ∈ S, ((g' ν x - g ν x) * V' ν x)^2 ≤ q ν)
    (hB : ∀ ν ∈ s, |𝔼 x ∈ S, (V' ν x - V ν x)| ≤ B ν)
    (hΓ : ∀ ν ∈ s, 𝔼 x ∈ S, (V' ν x - V ν x)^2 ≤ Γ ν) :
    |𝔼 x ∈ S, (∑ ν ∈ s, w ν * (g' ν x * V' ν x) - ∑ ν ∈ s, w ν * (g ν x * V ν x))| ≤
      ∑ ν ∈ s, w ν * (C * B ν + d ν) ∧
    𝔼 x ∈ S, (∑ ν ∈ s, w ν * (g' ν x * V' ν x) - ∑ ν ∈ s, w ν * (g ν x * V ν x))^2 ≤
      A * ∑ ν ∈ s, w ν * (2 * C^2 * Γ ν + 2 * q ν) := by
  have hA0 : 0 ≤ A := (sum_nonneg hw).trans hA
  let z (ν : ι) (x : Ω) := γ ν * (V' ν x - V ν x) + (g' ν x - g ν x) * V' ν x
  have hz (x : Ω) (hx : x ∈ S) :
      ∑ ν ∈ s, w ν * (g' ν x * V' ν x) - ∑ ν ∈ s, w ν * (g ν x * V ν x) =
        ∑ ν ∈ s, w ν * z ν x := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ν hν => ?_
    simp only [z, ← hg ν hν x hx]; ring
  have hz2 (x : Ω) (hx : x ∈ S) := congrArg (· ^ 2) (hz x hx)
  beta_reduce at hz2
  rw [expect_congr rfl hz, expect_congr rfl hz2]
  constructor
  · rw [expect_sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν hν => ?_)
    rw [← mul_expect, abs_mul, abs_of_nonneg (hw ν hν)]
    refine mul_le_mul_of_nonneg_left ?_ (hw ν hν)
    have he : 𝔼 x ∈ S, z ν x = γ ν * (𝔼 x ∈ S, (V' ν x - V ν x)) +
        𝔼 x ∈ S, (g' ν x - g ν x) * V' ν x := by
      rw [mul_expect, ← expect_add_distrib]
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hγ ν hν) (hB ν hν) (abs_nonneg _) hC
    · exact (expect_abs_le _ _).trans (hd ν hν)
  · refine (expect_le_expect fun x _ => weighted_sq_le s w (fun ν => z ν x) hw hA).trans ?_
    rw [← mul_expect, expect_sum_comm]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun ν hν => ?_) hA0
    rw [← mul_expect]
    refine mul_le_mul_of_nonneg_left ?_ (hw ν hν)
    have hp (x) (hx : x ∈ S) : (z ν x)^2 ≤ 2 * C^2 * (V' ν x - V ν x)^2 +
        2 * ((g' ν x - g ν x) * V' ν x)^2 := by
      have h1 : (γ ν * (V' ν x - V ν x))^2 ≤ C^2 * (V' ν x - V ν x)^2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ ν hν) 2
      have h3 := sq_nonneg (γ ν * (V' ν x - V ν x) - (g' ν x - g ν x) * V' ν x)
      simp only [z]; nlinarith only [h1, h3]
    refine (expect_le_expect hp).trans ?_
    rw [expect_add_distrib, ← mul_expect, ← mul_expect]
    exact add_le_add (mul_le_mul_of_nonneg_left (hΓ ν hν) (by positivity))
      (mul_le_mul_of_nonneg_left (hq ν hν) (by norm_num))

/-- The score of a prefix changes by at most `C₀` per position. -/
theorem score_prefix_step {n : ℕ} (d : Fin n → ℝ) {C₀ : ℝ} (h0 : 0 ≤ C₀) (hd : ∀ x, |d x| ≤ C₀)
    (o : Equiv.Perm (Fin n)) {s t : ℕ} (hst : s ≤ t) :
    |score d (orderedPrefix o t) - score d (orderedPrefix o s)| ≤ C₀ * (t - s : ℕ) := by
  have hsub : orderedPrefix o s ⊆ orderedPrefix o t := by
    intro x hx
    simp only [orderedPrefix, mem_filter, mem_univ, true_and] at hx ⊢; omega
  have hcard : (orderedPrefix o t \ orderedPrefix o s).card ≤ t - s := by
    have : (orderedPrefix o t \ orderedPrefix o s).map
        (o.symm.toEmbedding.trans Fin.valEmbedding) ⊆ Finset.Ico s t := by
      intro x hx
      simp only [mem_map, mem_sdiff, orderedPrefix, mem_filter, mem_univ, true_and] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.valEmbedding_apply,
        mem_Ico]
      omega
    simpa using card_le_card this
  unfold score
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hd x).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) h0

end WindowLong
