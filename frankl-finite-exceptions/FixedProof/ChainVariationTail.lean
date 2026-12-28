module

public import FixedProof.ChainScoreVariation
public import FixedProof.DesignationTail

@[expose] public section

open Finset
open scoped BigOperators Pointwise Classical

namespace Last

/-- Uniform exponential control of a chain increment, using the
without-replacement designation estimate on the two exchanged sets. -/
theorem chain_increment_tail {n m d k k' : ℕ}
    (hm : m ≤ n) (kk : k ≤ k') (ki : k' ≤ m) (kd : k' ≤ d)
    (room : d - k ≤ n - m) {c : Fin n → ℝ} (hc : Centred m c)
    {C Q ρ Y : ℝ} (hρ : 0 < ρ) (_hQ : 0 ≤ Q)
    (coord : ∀ x, |c x| ≤ C)
    (var : (((k' - k : ℕ) : ℝ) / (m : ℝ) * ∑ x ∈ inside n m, c x ^ 2) +
      (((k' - k : ℕ) : ℝ) / (n - m : ℕ) * ∑ x ∈ (inside n m)ᶜ, c x ^ 2) ≤ Q) :
    avg n m (fun σ => if Y < |lin c (chain m d σ k') - lin c (chain m d σ k)| then 1 else 0) ≤
      2 * Real.exp (-ρ * Y + ρ ^ 2 * Q * Real.exp (ρ * C)) := by
  obtain ⟨A, B, hA, hB, cA, cB, diff⟩ := chain_score_exchange_sets hm kk ki kd room c
  let f (x : Fin n) := ρ * c x
  let g (x : Fin n) := -ρ * c x
  have linF (X : Finset (Fin n)) : lin f X = ρ * lin c X := by simp only [lin, f, mul_sum]
  have linG (X : Finset (Fin n)) : lin g X = -ρ * lin c X := by simp only [lin, g, mul_sum]
  have hf : Centred m f := ⟨by rw [linF, hc.1, mul_zero], by rw [linF, hc.2, mul_zero]⟩
  have hg : Centred m g := ⟨by rw [linG, hc.1, mul_zero], by rw [linG, hc.2, mul_zero]⟩
  have cF (x : Fin n) : |f x| ≤ ρ * C := by
    rw [show f x = ρ * c x from rfl, abs_mul, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (coord x) hρ.le
  have cG (x : Fin n) : |g x| ≤ ρ * C := by
    rw [show g x = -ρ * c x from rfl, abs_mul, abs_neg, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (coord x) hρ.le
  have vars (d : Fin n → ℝ) (hd : ∀ x, d x ^ 2 = ρ ^ 2 * c x ^ 2) :
      ((A.card : ℝ) / (inside n m).card * ∑ x ∈ inside n m, d x ^ 2) +
        ((B.card : ℝ) / (inside n m)ᶜ.card * ∑ x ∈ (inside n m)ᶜ, d x ^ 2) ≤ ρ ^ 2 * Q := by
    simp only [hd, ← mul_sum, cA, cB, card_inside hm, card_outside hm]
    have e := mul_le_mul_of_nonneg_left var (sq_nonneg ρ)
    exact (show _ = ρ ^ 2 * _ by ring).le.trans e
  have tF := designation_score_tail hf hA hB cF (vars f (fun x => mul_pow _ _ _)) (ρ * Y)
  have tG := designation_score_tail hg hA hB cG (vars g (fun x => by dsimp [g]; ring)) (ρ * Y)
  calc
    _ ≤ avg n m (fun σ => (if ρ * Y < lin f (σ • B) - lin f (σ • A) then 1 else 0) +
      (if ρ * Y < lin g (σ • B) - lin g (σ • A) then 1 else 0)) := by
      apply avg_mono
      intro σ _
      rw [diff, linF, linF, linG, linG]
      by_cases h : Y < |lin c (σ • A) - lin c (σ • B)|
      · rw [ite_eq_left h]
        rcases lt_abs.mp h with hi | hi
        · have e := mul_lt_mul_of_pos_left hi hρ
          have hit : ρ * Y < -ρ * lin c (σ • B) - -ρ * lin c (σ • A) := by linarith only [e]
          rw [ite_eq_left hit]
          split_ifs <;> norm_num
        · have e := mul_lt_mul_of_pos_left hi hρ
          have hit : ρ * Y < ρ * lin c (σ • B) - ρ * lin c (σ • A) := by linarith only [e]
          rw [ite_eq_left hit]
          split_ifs <;> norm_num
      · rw [ite_eq_right h]
        split_ifs <;> norm_num
    _ ≤ _ := by
      rw [avg_add]
      exact (add_le_add tF tG).trans_eq (by ring)

end Last
