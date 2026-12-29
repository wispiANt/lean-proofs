module

public import Myers.SamplingScore
public import Myers.Expectation

@[expose] public section

/-! Endpoint conditions certify a nonpositive expected edge correction. -/
open Finset
namespace Myers.Sampling

def edgeAt (c : Row) (i : Fin 13) (t : ℚ) : ℚ :=
  c.cost i false + t * (c.cost i true - (c.cost i false : ℚ))

theorem edge_formula (c : Row) {n : ℕ} (r : Rel (Fin n)) (i : Fin 13) :
    ∑ a, ∑ b, c.cost i (r a b) =
    n^2 * c.cost i false + pairSum r * (c.cost i true - c.cost i false) := by
  have e (v : Bool) : c.cost i v = c.cost i false + edge v * (c.cost i true - c.cost i false) := by
    cases v <;> simp [edge]
  simp only [e (r _ _), pairSum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin, ← sum_mul]
  ring

theorem edge_bound {c : Row} {n : ℕ} {l u : ℚ} {r : Rel (Fin n)}
    (hn : 0 < n) (hl : l ≤ (pairSum r : ℚ)/n^2) (hu : (pairSum r : ℚ)/n^2 ≤ u)
    (h : ∀ i, edgeAt c i l ≤ 0 ∧ edgeAt c i u ≤ 0) : Allowed c r := by
  intro i
  have h0 : edgeAt c i ((pairSum r : ℚ)/n^2) ≤ 0 := by
    obtain ⟨h1,h2⟩ := h i
    unfold edgeAt at *
    rcases le_total (0 : ℚ) (c.cost i true - (c.cost i false : ℚ)) with hp | hp
    · exact (add_le_add_right (mul_le_mul_of_nonneg_right hu hp) _).trans h2
    · exact (add_le_add_right (mul_le_mul_of_nonpos_right hl hp) _).trans h1
  unfold edgeAt at h0
  rw [edge_formula]
  have pn : 0 < (n : ℚ) := by exact_mod_cast hn
  have h' : (n : ℚ)^2 * c.cost i false +
      pairSum r * (c.cost i true - (c.cost i false : ℚ)) ≤ 0 := by
    field_simp at h0
    linarith
  exact_mod_cast h'

end Myers.Sampling
