module

public import FixedProof.SignTail
public import FixedProof.CurvedSigns

@[expose] public section

open Finset

namespace Last.Signs

/-- Finite (18.9) and Lemma 44 give the input required by
`Curved.wrong_sign_tail` on each side. The conclusion is the squared
mass at the projected cutoff used by `Last.step_at_of_rounding`. -/
theorem projected_tail {α : Type*} [Fintype α] [DecidableEq α]
    (I : Finset α) (y y₀ : α → ℝ) {μ C κ leading comparisonError sizeError : ℝ}
    (hμ : 0 < μ) (hκ : κ < 1) (bound : ∀ x, -C ≤ y x)
    (size : -sizeError ≤ leading)
    (small : comparisonError + sizeError ≤ (1 - κ) * (1 / 16))
    (hole : ∀ G ⊆ I, μ ≤ (G.card : ℝ) →
      leading - (1 - κ) * mean G y ≤ comparisonError)
    (repeatLabel : ∀ G ⊆ Iᶜ, μ ≤ (G.card : ℝ) →
      leading - (1 - κ) * mean G y ≤ comparisonError) :
    (∑ x ∈ univ.filter (fun x => y₀ x < -(1 / 4)), y₀ x ^ 2) ≤
      4 * μ * C ^ 2 + 4 * ∑ x, (y x - y₀ x) ^ 2 := by
  classical
  have sign (G : Finset α) (hG : μ ≤ (G.card : ℝ))
      (h : leading - (1 - κ) * mean G y ≤ comparisonError) :
      -(1 / 16) * G.card ≤ ∑ x ∈ G, y x := by
    have gpos : (0 : ℝ) < G.card := hμ.trans_le hG
    exact mean_lower G y (card_pos.mp (by exact_mod_cast gpos)) hκ size h small
  have inner := Curved.wrong_sign_tail I y y₀ hμ (fun x _ => bound x)
    (fun G sub hG => sign G hG (hole G sub hG))
  have outer := Curved.wrong_sign_tail Iᶜ y y₀ hμ (fun x _ => bound x)
    (fun G sub hG => sign G hG (repeatLabel G sub hG))
  have divide (f : α → ℝ) : (∑ x ∈ I, f x) + ∑ x ∈ Iᶜ, f x = ∑ x, f x := by
    simpa only [union_compl] using (sum_union (disjoint_compl_right : Disjoint I Iᶜ) (f := f)).symm
  have mass := divide (fun x => if y₀ x < -(1 / 4) then y₀ x ^ 2 else 0)
  simp only [← sum_filter] at mass
  have difference := divide (fun x => (y x - y₀ x) ^ 2)
  linarith only [inner, outer, mass, difference]

end Last.Signs
