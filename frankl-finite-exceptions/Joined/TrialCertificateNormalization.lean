module

public import Joined.TrialCertifiedMean
public import Joined.TrialNormalizeAverage

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs

/-- Normalization in the coordinates of the certified survival sum. -/
theorem trial_certificate_normalization {Ω Γ : Type*}
    (ranks : Finset ℤ) (aggregates : ℤ → Finset Γ)
    (orders : ℤ → Γ → Finset Ω) (D : ℤ → Γ → Ω → ℝ)
    (g : ℤ → Γ → Ω → Bool)
    (S A K P ε B C : ℝ) (q : ℤ → ℝ)
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 0 < K) (hP : 0 < P) (hε : 0 ≤ ε)
    (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hq : ∀ i ∈ ranks, 0 ≤ q i ∧ q i ≤ 1)
    (hM : ∀ i ∈ ranks, q i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (horders : ∀ i ∈ ranks, ∀ a ∈ aggregates i, (orders i a).Nonempty)
    (hD : ∀ i ∈ ranks, ∀ a ∈ aggregates i, ∀ x ∈ orders i a, 0 ≤ D i a x ∧ D i a x ≤ B) :
    let I (i : ℤ) := decide (i ≤ 0)
    let σ (i : ℤ) (a : Γ) (x : Ω) : ℝ :=
      (if g i a x then 1 else 0) - (if I i then 1 else 0)
    let e (i : ℤ) := S / K + (ε + (1 + i.natAbs) / K) * S / P
    (∀ i ∈ ranks,
      (𝔼 a ∈ aggregates i, (trialNormalizer (orders i a) (D i a) - 1)^2) ≤ (C * e i)^2) →
    (∀ i ∈ ranks, (𝔼 a ∈ aggregates i, 𝔼 x ∈ orders i a, |σ i a x|) ≤ q i ^ 4) →
    (∑ i ∈ ranks, (𝔼 a ∈ aggregates i,
          |(∑ x ∈ orders i a, if g i a x then trialMass (orders i a) (D i a) x else 0) -
            baseline i -
            (𝔼 x ∈ orders i a, D i a x * σ i a x)|)) ≤
      128 * A * B * C * (S ^ 2 / K + ε * S ^ 2 / P + S ^ 3 / (K * P)) := by
  intro I σ e herr htail
  have h := trial_normalization_total ranks aggregates orders D g I S A K P ε B C q
    hS hA hK hP hε hB hC hq hM horders hD herr htail
  refine le_of_eq_of_le ?_ h
  refine sum_congr rfl fun i hi => expect_congr rfl fun a ha => ?_
  have hp := (trial_mass_probability (orders i a) (D i a) (horders i hi a ha)
    (fun x hx => (hD i hi a ha x hx).1)).2
  have he :
      (∑ x ∈ orders i a, if g i a x then trialMass (orders i a) (D i a) x else 0) -
        baseline i = ∑ x ∈ orders i a, trialMass (orders i a) (D i a) x * σ i a x := by
    calc
      _ = (∑ x ∈ orders i a, if g i a x then trialMass (orders i a) (D i a) x else 0) -
          (∑ x ∈ orders i a, trialMass (orders i a) (D i a) x) * baseline i := by
            rw [hp, one_mul]
      _ = _ := by
        rw [sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        simp only [σ, I, decide_eq_true_eq, baseline, mul_sub, mul_ite, mul_one, mul_zero]
  rw [he]

end Window.Pairs
