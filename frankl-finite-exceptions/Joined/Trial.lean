module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Joined.PairDefinitions

@[expose] public section

open Finset

namespace Window.Pairs

noncomputable section

/-- The finite law in §32.4 is normalized and nonnegative in both branches. -/
theorem trial_mass_probability {Ω : Type*} (S : Finset Ω) (D : Ω → ℝ)
    (hS : S.Nonempty) (hD : ∀ s ∈ S, 0 ≤ D s) :
    (∀ s ∈ S, 0 ≤ trialMass S D s) ∧ (∑ s ∈ S, trialMass S D s) = 1 := by
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  constructor
  · intro s hs
    unfold trialMass
    split
    · next h =>
      exact div_nonneg (hD s hs) (mul_nonneg hcard.le (by linarith))
    · exact inv_nonneg.mpr hcard.le
  · by_cases h : 1 ≤ trialNormalizer S D + trialNormalizer S D
    · have hmass (s : Ω) :
          trialMass S D s = D s / (S.card * trialNormalizer S D) :=
        ite_eq_left h
      simp_rw [hmass]
      have hspos : 0 < ∑ x ∈ S, D x := by
        have ht : 0 < trialNormalizer S D := by linarith
        simpa only [zero_mul] using (lt_div_iff₀ hcard).mp ht
      rw [← sum_div, trialNormalizer, mul_div_cancel₀ _ hcard.ne', div_self hspos.ne']
    · have hmass (s : Ω) : trialMass S D s = (S.card : ℝ)⁻¹ := ite_eq_right h
      simp only [hmass, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']

/-- For conditionally independent draws from the same aggregate, success of
at least one has probability (2p-p^2). The success gain is (p(1-p)). -/
theorem two_trial_gain {Ω : Type*} (S : Finset Ω) (m : Ω → ℝ) (ok : Ω → Bool)
    (hm : ∑ s ∈ S, m s = 1) :
    let p := ∑ s ∈ S, if ok s then m s else 0
    (∑ s ∈ S, ∑ t ∈ S, if ok s || ok t then m s * m t else 0) = p + p * (1 - p) := by
  let p := ∑ s ∈ S, if ok s then m s else 0
  change (∑ s ∈ S, ∑ t ∈ S, if ok s || ok t then m s * m t else 0) = _
  have h (s : Ω) :
      (∑ t ∈ S, if ok s || ok t then m s * m t else 0) =
        (if ok s then m s else 0) + (m s - (if ok s then m s else 0)) * p := by
    cases ok s
    · simp [p, mul_sum, mul_ite]
    · simp [← mul_sum, hm]
  simp_rw [h]
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hm]
  change p + (1 - p) * p = p + p * (1 - p)
  ring

end
end Window.Pairs
