module

public import Joined.EntropySampling

@[expose] public section

open Finset Window

namespace WindowRanks

private theorem cost_term_floor (p : ℝ) (N : ℝ) (hp : 0 ≤ p) (hN : 0 < N) :
    p - N⁻¹ ≤ p * Real.log (p*N) := by
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp, inv_nonneg.mpr hN.le]
  have hpn := mul_pos hp hN
  have hh := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hpn)) hp.le
  rw [Real.log_inv, mul_sub, mul_one, mul_neg] at hh
  have he : p * (p*N)⁻¹ = N⁻¹ := by field_simp [hp.ne', hN.ne']
  linarith only [hh,he]

/-- Conditioning an arbitrary finite law on an event of positive mass
preserves an o(r) entropy budget whenever the event has probability bounded
below. The reference remains uniform on the original sample space. -/
theorem cost_condition_on_event {Ω : Type*} [DecidableEq Ω] (S E : Finset Ω)
    (hE : E ⊆ S) (p : Ω → ℝ) (hp : IsFiniteLaw S p)
    (α : ℝ) (hα : 0 < α) (hαE : ∑ x ∈ E, p x = α) :
    let q (x : Ω) := if x ∈ E then p x / α else 0
    IsFiniteLaw S q ∧ cost S q ≤ (cost S p + 1) / α - Real.log α := by
  classical
  intro q
  have hS₀ : 0 < (S.card : ℝ) := by
    have hS : S.Nonempty := by
      by_contra! hz
      have hmass := hp.2
      rw [hz,sum_empty] at hmass
      exact zero_ne_one hmass
    exact_mod_cast hS.card_pos
  have hq₁ : ∑ x ∈ S, q x = 1 := by
    unfold q
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hE, ← sum_div, hαE, div_self hα.ne']
  refine ⟨⟨fun x hx => by
    unfold q
    split_ifs
    · exact div_nonneg (hp.1 x hx) hα.le
    · exact le_rfl, hq₁⟩, ?_⟩
  let N : ℝ := S.card
  let D (x : Ω) := p x * Real.log (p x * N)
  have hrest : -(1 : ℝ) ≤ ∑ x ∈ S \ E, D x := by
    calc
      _ ≤ -(((S \ E).card : ℝ) * N⁻¹) := by
        have h : ((S \ E).card : ℝ) ≤ S.card := by
          exact_mod_cast card_le_card (show S \ E ⊆ S from sdiff_subset)
        have H := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hS₀.le)
        change ((S \ E).card : ℝ) * N⁻¹ ≤ N * N⁻¹ at H
        rw [mul_inv_cancel₀ hS₀.ne'] at H
        linarith
      _ ≤ ∑ x ∈ S \ E, (p x - N⁻¹) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
        have hp₀ := sum_nonneg (s := S \ E) fun x hx => hp.1 x (mem_sdiff.mp hx).1
        linarith only [hp₀]
      _ ≤ _ := sum_le_sum fun x hx => cost_term_floor _ _ (hp.1 x (mem_sdiff.mp hx).1) hS₀
  have hD : ∑ x ∈ E, D x ≤ cost S p + 1 := by
    have H := sum_sdiff (f := D) hE
    change (∑ x ∈ S \ E, D x) + ∑ x ∈ E, D x = cost S p at H
    linarith only [hrest,H]
  have hcost : cost S q = (∑ x ∈ E, D x) / α - Real.log α := by
    unfold cost q
    simp only [apply_ite (fun t : ℝ => t * Real.log (t * S.card)), zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hE]
    have hrep (x : Ω) (_ : x ∈ E) :
        p x / α * Real.log (p x / α * S.card) = D x / α - (p x / α) * Real.log α := by
      by_cases hpx : p x = 0
      · simp [hpx,D]
      have ht : p x / α * (S.card : ℝ) = p x * N / α := by unfold N; ring
      rw [ht, Real.log_div (mul_ne_zero hpx hS₀.ne') hα.ne']
      unfold D
      ring
    rw [sum_congr rfl hrep, sum_sub_distrib, ← sum_div, ← sum_mul, ← sum_div, hαE,
      div_self hα.ne', one_mul]
  rw [hcost]
  exact sub_le_sub_right (div_le_div_of_nonneg_right hD hα.le) _

end WindowRanks
