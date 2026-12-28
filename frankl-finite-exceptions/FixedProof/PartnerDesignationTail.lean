module

public import FixedProof.ConditionalScoreTail
public import FixedProof.Scores.Greedy

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

private theorem orders_designation_tail {α : Type*} [DecidableEq α] {I X : Finset α} (hX : X ⊆ I)
    {c : α → ℝ} (center : ∑ x ∈ I, c x = 0)
    {M A V Y : ℝ} (M0 : 0 ≤ M) (coord : ∀ x ∈ I, |c x| ≤ M)
    (P : Finset (Fin (I \ X).card))
    (bias : (P.card : ℝ) / (I \ X).card * |∑ x ∈ X, c x| ≤ A)
    (proxy : (P.card : ℝ) / (I \ X).card * ∑ x ∈ I, c x ^ 2 ≤ V) :
    (𝔼 w : Od (I \ X), ii (Y ≤ |∑ x ∈ w.im P, c x|)) ≤
      2 * Real.exp (A - Y + V * Real.exp (2 * M)) := by
  rw [expect_im P (fun s => ii (Y ≤ |∑ x ∈ s, c x|))]
  exact complement_score_tail hX (by simpa using card_le_univ P) center M0 coord bias proxy

/-- For a fixed terminal row, the accepted partner event costs the tail
of the hole or repeat score, with the two conditional means and
variance proxies expressed on the original sides. -/
theorem partner_exceptions_of_designations {α : Type*} [DecidableEq α]
    {I O X Y : Finset α} (hX : X ⊆ I) (hY : Y ⊆ O)
    {c : α → ℝ} (cI : ∑ x ∈ I, c x = 0) (cO : ∑ x ∈ O, c x = 0)
    {M A V D : ℝ} (M0 : 0 ≤ M)
    (coordI : ∀ x ∈ I, |c x| ≤ M) (coordO : ∀ x ∈ O, |c x| ≤ M)
    (H : Finset (Fin (I \ X).card)) (R : Finset (Fin (O \ Y).card))
    (biasI : (H.card : ℝ) / (I \ X).card * |∑ x ∈ X, c x| ≤ A)
    (biasO : (R.card : ℝ) / (O \ Y).card * |∑ x ∈ Y, c x| ≤ A)
    (proxyI : (H.card : ℝ) / (I \ X).card * ∑ x ∈ I, c x ^ 2 ≤ V)
    (proxyO : (R.card : ℝ) / (O \ Y).card * ∑ x ∈ O, c x ^ 2 ≤ V)
    (event : Od (I \ X) → Od (O \ Y) → Prop)
    (bad : ∀ w v, event w v → D / 2 <
      (∑ x ∈ v.im R, c x) - ∑ x ∈ w.im H, c x) :
    E2 (I \ X) (O \ Y) (fun w v => ii (event w v)) ≤
      4 * Real.exp (A - D / 4 + V * Real.exp (2 * M)) := by
  let p := fun w : Od (I \ X) => ii (D / 4 ≤ |∑ x ∈ w.im H, c x|)
  let q := fun v : Od (O \ Y) => ii (D / 4 ≤ |∑ x ∈ v.im R, c x|)
  have cmp (w : Od (I \ X)) (v : Od (O \ Y)) : ii (event w v) ≤ p w + q v := by
    by_cases he : event w v
    · rw [ii_true he]
      have ht := bad w v he
      have hor : D / 4 ≤ |∑ x ∈ w.im H, c x| ∨ D / 4 ≤ |∑ x ∈ v.im R, c x| := by
        by_contra! hboth
        linarith only [ht, hboth.1, hboth.2, neg_le_abs (∑ x ∈ w.im H, c x),
          le_abs_self (∑ x ∈ v.im R, c x)]
      rcases hor with hi | ho
      · rw [show p w = 1 from ii_true hi]
        exact le_add_of_nonneg_right (ii_nonneg _)
      · rw [show q v = 1 from ii_true ho]
        exact le_add_of_nonneg_left (ii_nonneg _)
    · rw [ii_false he]
      exact add_nonneg (ii_nonneg _) (ii_nonneg _)
  refine (E2_mono cmp).trans ?_
  rw [E2_add]
  have h₁ : E2 (I \ X) (O \ Y) (fun w _ => p w) = 𝔼 w : Od (I \ X), p w := by simp [E2]
  have h₂ : E2 (I \ X) (O \ Y) (fun _ v => q v) = 𝔼 v : Od (O \ Y), q v := by simp [E2]
  rw [h₁, h₂]
  exact (add_le_add (orders_designation_tail hX cI M0 coordI H biasI proxyI)
    (orders_designation_tail hY cO M0 coordO R biasO proxyO)).trans_eq (by ring)

end Last
