module

public import FixedProof.Definitions
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Curved

/-- Beyond the clipping band, every modified decision different from
the block decision requires a score at least half as large as the offset.
This holds uniformly over the original decision at that layer. -/
theorem modified_tail_outside_band {b D j Z : ℝ} {f : Prop}
    (hb : 1 ≤ b) (hD : 0 ≤ D) (far : 4 * b * D ≤ |j|)
    (bad : ¬ (accept b D (j - Z) f ↔ j ≤ 0)) :
    |j| / 2 ≤ |Z| := by
  have hbD := mul_le_mul_of_nonneg_right hb hD
  by_cases hj : j ≤ 0
  · have no : ¬ accept b D (j - Z) f := fun a => bad ⟨fun _ => hj, fun _ => a⟩
    have lo : -(2 * b * D) ≤ j - Z := by
      by_contra! h
      exact no ⟨by linarith only [h, hD, hbD], Or.inl (by linarith only [h])⟩
    rw [abs_of_nonpos hj] at far ⊢
    linarith only [far, lo, neg_le_abs Z]
  · have yes : accept b D (j - Z) f := by
      by_contra no
      exact bad ⟨fun h => (no h).elim, fun h => (hj h).elim⟩
    rw [abs_of_pos (lt_of_not_ge hj)] at far ⊢
    have up : j - Z ≤ D := yes.1
    linarith only [far, up, hbD, hD, le_abs_self Z]

end Curved
