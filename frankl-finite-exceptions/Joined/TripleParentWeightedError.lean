module

public import Joined.Trial
public import Joined.TrialClippedPair
public import Joined.TrialNormalizeAverage

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1800000

theorem triple_parent_weighted_error {Γ Ω : Type*}
    (Z : Finset ℤ) (aggregates : ℤ → Finset Γ) (orders : ℤ → Γ → Finset Ω)
    (D : ℤ → Γ → Ω → ℝ) (g : ℤ → Γ → Ω → Bool)
    (truth : ℤ → Γ → Bool) (parent : ℤ → Γ → ℝ)
    (P A C B H ε : ℝ) (hε : 0 ≤ ε) (q : ℤ → ℝ)
    (hP : 1 ≤ P) (hA : 1 ≤ A) (hC : 0 ≤ C) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (hq : ∀ z ∈ Z, 0 ≤ q z ∧ q z ≤ 1)
    (hM : ∀ z ∈ Z, q z ^ 4 * (z.natAbs : ℝ) ^ 16 ≤ A ^ 4 * P ^ 16)
    (ho : ∀ z ∈ Z, ∀ a ∈ aggregates z, (orders z a).Nonempty)
    (hd : ∀ z ∈ Z, ∀ a ∈ aggregates z, ∀ x ∈ orders z a, 0 ≤ D z a x ∧ D z a x ≤ B)
    (hp : ∀ z ∈ Z, ∀ a ∈ aggregates z, 0 ≤ parent z a ∧ parent z a ≤ H)
    (hc : ∀ z ∈ Z, ∀ a ∈ aggregates z, ∀ x ∈ orders z a, g z a x = true → truth z a = true)
    (hn : ∀ z ∈ Z, (𝔼 a ∈ aggregates z, (trialNormalizer (orders z a) (D z a) - 1)^2) ≤ (C*(P/P^2 + (ε+(1+z.natAbs)/P^2)*P/P))^2) :
    let σ (z : ℤ) (a : Γ) (x : Ω) := (if g z a x then (1 : ℝ) else 0) - baseline z
    (∀ z ∈ Z, (𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, |σ z a x|) ≤ q z ^ 4) →
    (∑ z ∈ Z, 𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, parent z a * D z a x * σ z a x) -
      H*(128*A*B*C*(P^2/P^2 + ε*P^2/P + P^3/(P^2*P))) ≤
      ∑ z ∈ Z, 𝔼 a ∈ aggregates z, parent z a * ((if truth z a then 1 else 0) - baseline z) := by
  intro σ ht
  have hP' : 0 < P := by linarith
  rw [sub_le_comm, ← sum_sub_distrib]
  have herr := trial_normalization_total Z aggregates orders D g (fun i => decide (i ≤ 0))
    P A (P^2) P ε B C q hP hA (by positivity) hP' hε hB hC hq hM ho hd hn
  simp only [decide_eq_true_eq] at herr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (herr ht) hH)
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [mul_expect, ← expect_sub_distrib]
  refine expect_le_expect fun a ha => ?_
  let m := trialMass (orders z a) (D z a)
  let y := (if truth z a then (1 : ℝ) else 0) - baseline z
  let t := ∑ x ∈ orders z a, m x * σ z a x
  let u := 𝔼 x ∈ orders z a, D z a x * σ z a x
  obtain ⟨hm,hunit⟩ := trial_mass_probability _ _ (ho z hz a ha)
    (fun x hx => (hd z hz a ha x hx).1)
  have hy : t ≤ y := by
    calc
      _ ≤ ∑ x ∈ orders z a, m x * y := by
        refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hm x hx)
        unfold σ y
        by_cases h : g z a x = true
        · simp [h, hc z hz a ha x hx h]
        · simp only [ite_eq_right h]
          split <;> linarith
      _ = y := by rw [← sum_mul, show ∑ x ∈ orders z a, m x = 1 from hunit, one_mul]
  simp only [mul_assoc (parent z a), ← mul_expect]
  change parent z a * u - parent z a * y ≤ H * |t-u|
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left (show u-y ≤ |t-u| by linarith [neg_le_abs (t-u)])
    (hp z hz a ha).1).trans (mul_le_mul_of_nonneg_right (hp z hz a ha).2 (abs_nonneg _))

end Window.Pairs
