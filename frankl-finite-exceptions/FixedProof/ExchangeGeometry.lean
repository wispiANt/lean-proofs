module

public import FixedProof.Exchange.Model
public import FixedProof.Scores.L41C

@[expose] public section

namespace Last

/-- At a cut the original and modified tests have the same central levels.
These levels meet the geometric assumptions of the log-free Lemma 45. -/
theorem Cut.exchange_geometry {r n t u d m K L : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (c : Cut r n t u d m K h η F)
    (hη : 5 * r ^ 2 * η ≤ 1) (hL : 1 ≤ L) (room : 12 * r ^ 3 * L ≤ m) :
    Exchange.Geometry r m (n - m) L K ((d : ℤ) - K) h := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast c.hr
  have r0 : (0 : ℝ) ≤ r := by positivity
  have hsmall : (r : ℝ) * h ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left c.hhη r0).trans c.hη
  have ηsmall : η ≤ 1 / 100 := by
    have hη0 : 0 ≤ η := c.hh.le.trans c.hhη
    nlinarith only [c.hη, mul_nonneg (show 0 ≤ (r : ℝ) - 1 by linarith) hη0]
  have N : (99 / 100 : ℝ) * m ≤ (n - m : ℕ) := by
    rw [Nat.cast_sub (show m ≤ n by have := c.hdm; omega)]
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)).trans c.hN
  obtain ⟨ρ, -, -, -, -, -, hi, ho⟩ := c.row_shares hη
  have bounds {p M : ℝ} (hp : 0 ≤ p)
      (hs : |((r : ℝ) - 1) * (p / (M - p)) - 1| ≤ 4 * r * h) :
      0 < p ∧ p < M := by
    have hz := (abs_le.mp hs).1
    have hq : 0 < ((r : ℝ) - 1) * (p / (M - p)) := by linarith
    have hd : 0 < p / (M - p) := pos_of_mul_pos_right hq (by linarith)
    exact ⟨lt_of_le_of_ne hp (by rintro rfl; simp at hd),
      sub_pos.mp ((div_pos_iff.mp hd).resolve_right (fun h => not_lt_of_ge hp h.1)).2⟩
  obtain ⟨Ki, Km⟩ := bounds (Nat.cast_nonneg K) hi
  have Ek : (0 : ℝ) ≤ (d : ℝ) - K := sub_nonneg.mpr (by exact_mod_cast c.hKd)
  obtain ⟨E0, EN⟩ := bounds Ek ho
  refine ⟨c.hr, hL, room, N, c.hh.le, by linarith, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast Ki
  · exact_mod_cast Km
  · exact_mod_cast E0
  · exact_mod_cast EN
  · simpa using hi
  · simpa using ho

end Last
