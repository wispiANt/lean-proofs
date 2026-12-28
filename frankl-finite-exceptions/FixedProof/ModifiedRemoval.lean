module

public import FixedProof.Locate.Master
public import FixedProof.NormalizedOffset
public import FixedProof.ModifiedTest

@[expose] public section

open Finset

namespace Locate

/-- A removed member in the modified test lies in a fixed negative tail
whenever the offset term and normalizer satisfy the bounds of Lemma 61. -/
theorem removed_score_negative {j Z e P δ d a σ : ℝ}
    (hδ : 0 < δ) (hd : 0 < d) (hσ : σ ≤ d * P)
    (hoffset : a / d = Z - j + e) (he : e ≤ δ * P / 2)
    (removed : δ * P < j - Z) : a ≤ -(δ * σ / 2) := by
  have ha := (div_eq_iff hd.ne').mp hoffset
  have h₁ : Z - j + e ≤ -(δ * P / 2) := by linarith only [he, removed]
  have h₂ := mul_le_mul_of_nonneg_right h₁ hd.le
  have h₃ := mul_le_mul_of_nonneg_left hσ (show 0 ≤ δ / 2 by positivity)
  nlinarith only [ha, h₂, h₃]

end Locate

namespace Last

/-- Removed members of the original family enter the negative score tail
from Theorem 56's packet comparison. The event is measured on the whole
uniform slice just as in Lemma 44. -/
theorem modified_removal_of_tail {r n t u d m K L : ℕ} {h η δ : ℝ}
    {F : Finset (Finset (Fin n))} {a : Fin n → ℝ}
    (cut : Cut r n t u d m K h η F) (shifted : Shifted F)
    (total : ∑ i, a i = 0) (hδ : 0 < δ) (ht : (t : ℝ) ≤ δ * √(m : ℝ) / 2)
    (cap : ∀ i j : Fin n, i.val < m → m ≤ j.val → normalizedScore m a i - normalizedScore m a j ≤ 1)
    (hell : (d : ℝ) * (m / n : ℝ) - K ≤ t)
    (dlo : 1 / 2 ≤ (lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ)) * √(m : ℝ)) :
    Locate.E d (fun X => by classical
      let j : ℤ := ((X ∩ inside n m).card : ℤ) - K
      let f := Test.scoreClip r m d K L (δ * √(m : ℝ)) (normalizedScore m a) F shifted cap
      exact if X ∈ F ∧ ¬ f.acc j X then 1 else 0) ≤
      Locate.E d (Locate.famA F a (δ / 4)) := by
  classical
  apply Locate.E_mono
  intro X hX
  dsimp only
  split_ifs with hbad
  · let j : ℤ := ((X ∩ inside n m).card : ℤ) - K
    let Δ := lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ)
    have Δ0 : 0 < Δ :=
      pos_of_mul_pos_left (by change 1 / 2 ≤ Δ * √(m : ℝ) at dlo; linarith) (Real.sqrt_nonneg _)
    have hmn : m < n := by have := cut.N0; omega
    have offset := normalized_offset cut.m0 hmn total hX
      (j := j) (K := K) (by dsimp [j]; ring) Δ0
    have lost : δ * √(m : ℝ) < (j : ℝ) - lin (normalizedScore m a) X := by
      by_contra! contrary
      exact hbad.2 ⟨contrary, Or.inr hbad.1⟩
    have neg := Locate.removed_score_negative hδ Δ0 dlo offset (hell.trans ht) lost
    unfold Locate.famA Locate.evA
    rw [ite_eq_left]
    constructor
    · simp [ind, hbad.1]
    · linarith only [neg]
  · unfold Locate.famA Locate.evA
    split_ifs <;> norm_num

end Last
