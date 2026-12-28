module

public import FixedProof.LongClipPowers

@[expose] public section

namespace Last

/-- The long clip is an arbitrarily small fraction of the cut width
once the cut quality is sufficiently small. -/
theorem long_clip_fraction (M : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {r n m t u d K : ℕ} {h η : ℝ}
      {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ γ →
      M * (⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) ≤ (m : ℝ) := by
  let C := max 1 M
  have C1 : 1 ≤ C := le_max_left _ _
  have C0 : 0 < C := by linarith
  refine ⟨1 / C ^ 5, by positivity, ?_⟩
  intro r n m t u d K h η F cut hη
  let A := (m : ℝ) ^ (1 / 10 : ℝ)
  obtain ⟨A1, eP, eM, eL, _⟩ := long_clip_powers cut.m0
  change 1 ≤ A at A1
  change √(m : ℝ) = A ^ 5 at eP
  change (m : ℝ) = A ^ 10 at eM
  change ((⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) : ℝ) ≤ A ^ 6 at eL
  have q := le_of_one_div_le_one_div cut.P0 (cut.P_inv_le.trans hη)
  rw [eP] at q
  have ca : C ≤ A := (pow_le_pow_iff_left₀ C0.le (by linarith) (by norm_num : (5 : ℕ) ≠ 0)).mp q
  have a4 : A ≤ A ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ A1 (by norm_num : (1 : ℕ) ≤ 4)
  calc
    _ ≤ C * (⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
    _ ≤ A ^ 4 * A ^ 6 :=
      mul_le_mul (ca.trans a4) eL (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [eM, ← pow_add]

end Last
