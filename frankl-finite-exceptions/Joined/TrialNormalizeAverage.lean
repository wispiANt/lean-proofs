module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.TrialNormalize
public import Joined.TrialRankTails

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs
noncomputable section

/-- Average the normalized-to-unnormalized error in §32.6(2) over
aggregates. The square root of the unconditional deviation probability
is sufficient, even if the deviation and normalizer are dependent. -/
theorem trial_normalization_average {Ω Γ : Type*}
    (aggregates : Finset Γ) (orders : Γ → Finset Ω) (D : Γ → Ω → ℝ)
    (B E q : ℝ) (hB : 1 ≤ B) (hE : 0 ≤ E) (hq : 0 ≤ q)
    (horders : ∀ a ∈ aggregates, (orders a).Nonempty)
    (hD : ∀ a ∈ aggregates, ∀ x ∈ orders a, 0 ≤ D a x ∧ D a x ≤ B)
    (g : Γ → Ω → Bool) (I : Bool) :
    let σ (a : Γ) (x : Ω) : ℝ := (if g a x then 1 else 0) - (if I then 1 else 0)
    (𝔼 a ∈ aggregates, (trialNormalizer (orders a) (D a) - 1)^2) ≤ E^2 →
    (𝔼 a ∈ aggregates, 𝔼 x ∈ orders a, |σ a x|) ≤ q^2 →
    (𝔼 a ∈ aggregates,
        |(∑ x ∈ orders a, trialMass (orders a) (D a) x * σ a x) -
          (𝔼 x ∈ orders a, D a x * σ a x)|) ≤ 2 * B * E * q := by
  intro σ hnormal htail
  let m (a : Γ) := |trialNormalizer (orders a) (D a) - 1|
  let p (a : Γ) := 𝔼 x ∈ orders a, |σ a x|
  have hp (a : Γ) (ha : a ∈ aggregates) : 0 ≤ p a ∧ p a ≤ 1 := by
    refine ⟨expect_nonneg fun x _ => abs_nonneg _, expect_le (horders a ha) ?_⟩
    intro x _
    dsimp [σ]
    cases g a x <;> cases I <;> norm_num
  have hm2 : (𝔼 a ∈ aggregates, m a ^ 2) ≤ E ^ 2 := by
    simpa only [m, sq_abs] using hnormal
  have hp2 : (𝔼 a ∈ aggregates, p a ^ 2) ≤ q ^ 2 := calc
    _ ≤ 𝔼 a ∈ aggregates, p a := expect_le_expect fun a ha =>
      by nlinarith only [mul_nonneg (hp a ha).1 (sub_nonneg.mpr (hp a ha).2)]
    _ ≤ _ := htail
  have hprod : (𝔼 a ∈ aggregates, m a * p a) ≤ E * q := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hE hq)
    calc
      _ ≤ (𝔼 a ∈ aggregates, m a ^ 2) * (𝔼 a ∈ aggregates, p a ^ 2) :=
        expect_mul_sq_le_sq_mul_sq aggregates m p
      _ ≤ E ^ 2 * q ^ 2 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 𝔼 a ∈ aggregates, 2 * B * (m a * p a) := by
      apply expect_le_expect
      intro a ha
      simpa only [m, p, Finset.expect_eq_sum_div_card, σ, mul_assoc] using
        trial_normalization_error (orders a) (D a) (horders a ha) B hB (hD a ha) (g a) I
    _ = 2 * B * (𝔼 a ∈ aggregates, m a * p a) := by
      simp only [Finset.expect_eq_sum_div_card, ← Finset.mul_sum]
      ring
    _ ≤ (2 * B) * (E * q) := mul_le_mul_of_nonneg_left hprod (by linarith)
    _ = _ := by ring
/-- The signed normalization correction in §32.6(2), accumulated over
the finite rank window. The conditional normalizer estimate and the
unconditional tail bound can be verified separately on the same law. -/
theorem trial_normalization_total {Ω Γ : Type*}
    (ranks : Finset ℤ) (aggregates : ℤ → Finset Γ)
    (orders : ℤ → Γ → Finset Ω) (D : ℤ → Γ → Ω → ℝ)
    (g : ℤ → Γ → Ω → Bool) (I : ℤ → Bool)
    (S A K P ε B C : ℝ) (q : ℤ → ℝ)
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 0 < K) (hP : 0 < P) (hε : 0 ≤ ε)
    (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hq : ∀ i ∈ ranks, 0 ≤ q i ∧ q i ≤ 1)
    (hM : ∀ i ∈ ranks, q i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (horders : ∀ i ∈ ranks, ∀ a ∈ aggregates i, (orders i a).Nonempty)
    (hD : ∀ i ∈ ranks, ∀ a ∈ aggregates i, ∀ x ∈ orders i a, 0 ≤ D i a x ∧ D i a x ≤ B) :
    let σ (i : ℤ) (a : Γ) (x : Ω) : ℝ :=
      (if g i a x then 1 else 0) - (if I i then 1 else 0)
    let e (i : ℤ) := S / K + (ε + (1 + i.natAbs) / K) * S / P
    (∀ i ∈ ranks,
      (𝔼 a ∈ aggregates i, (trialNormalizer (orders i a) (D i a) - 1)^2) ≤ (C * e i)^2) →
    (∀ i ∈ ranks, (𝔼 a ∈ aggregates i, 𝔼 x ∈ orders i a, |σ i a x|) ≤ q i ^ 4) →
    (∑ i ∈ ranks, (𝔼 a ∈ aggregates i,
          |(∑ x ∈ orders i a, trialMass (orders i a) (D i a) x * σ i a x) -
            (𝔼 x ∈ orders i a, D i a x * σ i a x)|)) ≤
      128 * A * B * C * (S ^ 2 / K + ε * S ^ 2 / P + S ^ 3 / (K * P)) := by
  intro σ e hnormal htail
  have hS' : 0 < S := by linarith
  have he (i : ℤ) : 0 ≤ e i := by dsimp [e]; positivity
  have hBC : 0 ≤ 2 * B * C := by positivity
  calc
    _ ≤ ∑ i ∈ ranks, (2 * B * C) * (q i * e i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hqi, hqi1⟩ := hq i hi
      have h := trial_normalization_average (aggregates i) (orders i) (D i)
        B (C * e i) (q i ^ 2) hB (mul_nonneg hC (he i)) (sq_nonneg _)
        (horders i hi) (hD i hi) (g i) (I i) (hnormal i hi)
        (by simpa only [← pow_mul] using htail i hi)
      refine h.trans ?_
      have hq2 : q i ^ 2 ≤ q i := by nlinarith only [mul_nonneg hqi (sub_nonneg.mpr hqi1)]
      calc
        _ = (2 * B * C) * (q i ^ 2 * e i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq2 (he i)) hBC
    _ = (2 * B * C) * (∑ i ∈ ranks, q i * e i) := by rw [Finset.mul_sum]
    _ ≤ (2 * B * C) * (64 * A * (S ^ 2 / K + ε * S ^ 2 / P + S ^ 3 / (K * P))) :=
      mul_le_mul_of_nonneg_left
        (trial_normalization_rank_budget ranks S A K P ε q hS hA hK hP hε hq hM) hBC
    _ = _ := by ring

end
end Window.Pairs
