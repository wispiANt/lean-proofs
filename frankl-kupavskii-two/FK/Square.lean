module

public import FK.SquarePointwise
public import FK.SquareScalar

@[expose] public section

/-! The square-test contradiction on any finite layer satisfying the
critical-layer spectral, coefficient and moment estimates. -/

namespace FK
open EMC.Cert (κ d H3 H4 H22)
open EMC FK.Cert

set_option maxHeartbeats 1000000
variable {p : Params} {a M lo hi : ℝ}

private lemma Square.terms_le {k m w U₂ YL Q₃ Q₄ : ℝ} (sg : Signs p k a M lo hi)
    (hU₂ : U₂ ≤ B2 k a m w) (hYL : d k * w ≤ YL)
    (ht : P3 p k * Q₃ + P4 p k * Q₄ ≤ (P3 p k * M + P4 p k * (M)^2) * w) :
    Square.terms p k U₂ (c k a) (a) 0 w (H3 k * Q₃) (H22 k * w ^ 2 + H4 k * Q₄)
      w w m YL ((c k a + d k * a) * w + (1 + d k) * (H3 k * Q₃)) ≤ F p k a M m w := by
  have hR := sg.R_pos
  unfold Square.terms F
  unfold P3 P4 at ht ⊢
  linear_combination hU₂ + 6 * R p k * hYL + ht

/-- The spectral estimates, swap inequalities, marked-pair bound and moments
at the critical density violate the sum-of-squares inequality. -/
theorem square_contradiction {α ι : Type*} [Fintype ι] {A : Finset α} {G U L : α → ℝ}
    {k : ℕ} {m w : ℝ} {coeff : ι → ℝ} (sg : Signs p k a M lo hi) (hA : A.Nonempty)
    (hG01 : ∀ x ∈ A, G x = 0 ∨ G x = 1) (hY : ∀ x ∈ A, 0 ≤ G x * U x)
    (hG : avg A G = a) (hU : avg A U = c k a) (hL : avg A L = 0)
    (hL2 : avg A (fun x => L x ^ 2) = w) (hGL : avg A (fun x => G x * L x) = w)
    (hUL : avg A (fun x => U x * L x) = w) (hm : avg A (fun x => G x * U x) = m)
    (hYL : d k * w ≤ avg A (fun x => G x * U x * L x))
    (hproj : avg A (fun x => (U x + d k * G x) * L x ^ 2) =
      (c k a + d k * a) * w + (1 + d k) * avg A (fun x => L x ^ 3))
    (hU2 : avg A (fun x => U x ^ 2) ≤ B2 k a m w) (hw : w = κ k * ∑ r, coeff r ^ 2)
    (hL3 : avg A (fun x => L x ^ 3) = H3 k * (κ k * ∑ r, coeff r ^ 3))
    (hL4 : avg A (fun x => L x ^ 4) = H22 k * w ^ 2 + H4 k * (κ k * ∑ r, coeff r ^ 4))
    (h3 : κ k * (∑ r, coeff r ^ 3) ≤ M * w)
    (hmLo : lo ≤ m) (hmHi : m ≤ hi) (hwLo : wLo k a m ≤ w) (hwHi : w ≤ wHi k a m) : False := by
  have hK : 0 ≤ κ k := by unfold κ; positivity
  have ht := Square.tangent sg hK hw h3
  have hpos := Square.expectation (L := L) sg hA hG01 hY
  rw [hG, hU, hL, hGL, hUL, hm, hL2, hproj, hL3, hL4] at hpos
  exact (Square.negative sg hmLo hmHi hwLo hwHi).not_ge
    (hpos.trans (Square.terms_le sg hU2 hYL ht))

end FK
