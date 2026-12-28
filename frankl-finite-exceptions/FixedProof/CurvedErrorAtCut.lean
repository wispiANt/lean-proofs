module

public import FixedProof.FiniteTiltedComparison

@[expose] public section

namespace Nonlinear

open Last Last.Comp

set_option maxHeartbeats 700000 in
/-- The remaining terms after extracting the R62 clipping cost are
uniformly small on the five normalized range-III scales. -/
theorem curved_error_at_cut {r : ℕ} (hr : 3 ≤ r) {A C E₄ M₄ M₆ V R₆₂ δ e : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hE₄ : 0 ≤ E₄) (hM₄ : 0 ≤ M₄) (hM₆ : 0 ≤ M₆)
    (hV : 0 ≤ V) (hR : 0 ≤ R₆₂) (hδ : 0 < δ) (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n m : ℕ} {c : Fin n → ℝ} {S h z rate : ℝ},
      0 < (m : ℝ) → 0 ≤ h → 0 ≤ S → 0 ≤ z → z ≤ 1 →
      S / √(m : ℝ) ≤ z → 1 / √(m : ℝ) ≤ z →
      normSq c ≤ A * S ^ (2 : ℕ) → (r : ℝ) ≤ rate → rate ≤ 6 * (r : ℝ) →
      let P : ℝ := √(m : ℝ)
      let B : ℝ := 1 + h * S ^ (2 : ℕ)
      let C₀ : ℝ := 48 * (r : ℝ)
      let tail : ℝ := readingTail r C₀ (5 / 6) δ (normSq c / m)
      let budget : ℝ := tiltChargeScale r A e M₄ V
      (10 * C * (2 * budget) ^ (2 : ℕ) +
        (Real.exp (3 * C₀ + (3 * C₀) ^ (2 : ℕ) / (2 * (r : ℝ))) + tail) * budget ^ (2 : ℕ)) *
          (B * (S / P)) + 720 * rate * A * normSq c / P ^ (2 : ℕ) +
        √(E₄ * (64 * rate ^ (2 : ℕ) * (M₆ + scoreMoment V 6))) / P ^ (2 : ℕ) + tail * R₆₂ ≤
        K * (z * B) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  let b : ℝ := (r : ℝ) - 1
  let C₀ : ℝ := 48 * (r : ℝ)
  let L : ℝ := 16 * b ^ (2 : ℕ) * Real.exp (3 * C₀) / ((1 - (5 / 6 : ℝ) / b) ^ (2 : ℕ) * δ ^ (2 : ℕ))
  let budget : ℝ := tiltChargeScale r A e M₄ V
  let D : ℝ := Real.exp (3 * C₀ + (3 * C₀) ^ (2 : ℕ) / (2 * (r : ℝ))) + L * A
  let K₀ : ℝ := 10 * C * (2 * budget) ^ (2 : ℕ) + D * budget ^ (2 : ℕ)
  let J : ℝ := √(E₄ * (64 * (6 * (r : ℝ)) ^ (2 : ℕ) * (M₆ + scoreMoment V 6)))
  have A0 : 0 ≤ A := by linarith
  have L0 : 0 ≤ L := by dsimp [L]; positivity
  have K00 : 0 ≤ K₀ := by dsimp [K₀, D]; positivity
  have J0 : 0 ≤ J := Real.sqrt_nonneg _
  let K : ℝ := 1 + K₀ + 4320 * (r : ℝ) * A ^ (2 : ℕ) + J + L * A * R₆₂
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro n m c S h z rate m0 h0 S0 z0 z1 ρ pz nrm rate1 rate2 P B C₀' tail budget'
  have rate0 : 0 ≤ rate := (Nat.cast_nonneg r).trans rate1
  have B1 : 1 ≤ B := by dsimp [B]; have := mul_nonneg h0 (sq_nonneg S); linarith
  have B0 : 0 ≤ B := zero_le_one.trans B1
  have P0 : 0 < P := Real.sqrt_pos.mpr m0
  have Q0 : 0 ≤ normSq c / m := by unfold normSq; positivity
  have Qz : normSq c / m ≤ A * z := by
    have nz : (S / P) ^ (2 : ℕ) ≤ z := by
      have p := pow_le_pow_left₀ (div_nonneg S0 P0.le) ρ 2
      nlinarith only [p, mul_le_of_le_one_left z0 z1]
    calc
      _ ≤ A * (S / P) ^ (2 : ℕ) := by
        rw [div_pow, show P ^ (2 : ℕ) = m from Real.sq_sqrt m0.le]
        exact (div_le_div_of_nonneg_right nrm m0.le).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left nz A0
  have tailz : tail ≤ L * (A * z) :=
    (readingTail_le_energy (r := r) (C₀ := C₀) (α := 5 / 6) Q0 (by linarith only [r3]) (by omega) hδ).2.trans
      (mul_le_mul_of_nonneg_left Qz L0)
  have tailA : tail ≤ L * A := tailz.trans (by
    nlinarith only [mul_le_of_le_one_right (show 0 ≤ L * A by positivity) z1])
  have first : (10 * C * (2 * budget') ^ (2 : ℕ) +
        (Real.exp (3 * C₀' + (3 * C₀') ^ (2 : ℕ) / (2 * (r : ℝ))) + tail) * budget' ^ (2 : ℕ)) *
      (B * (S / P)) ≤ K₀ * (z * B) := by
    calc
      _ ≤ K₀ * (B * (S / P)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg B0 (div_nonneg S0 P0.le))
        dsimp [K₀, D]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
          (add_le_add (le_refl _) tailA) (sq_nonneg budget))
      _ ≤ _ := by
        rw [mul_comm z B]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ρ (by linarith)) K00
  have odd : 720 * rate * A * normSq c / P ^ (2 : ℕ) ≤ (4320 * (r : ℝ) * A ^ (2 : ℕ)) * z := by
    rw [show P ^ (2 : ℕ) = m from Real.sq_sqrt m0.le, mul_div_assoc]
    have h := mul_le_mul (mul_le_mul_of_nonneg_right rate2 (show 0 ≤ 720 * A by positivity))
      Qz Q0 (by positivity : 0 ≤ 6 * (r : ℝ) * (720 * A))
    nlinarith only [h]
  have rare : √(E₄ * (64 * rate ^ (2 : ℕ) * (M₆ + scoreMoment V 6))) / P ^ (2 : ℕ) ≤ J * z := by
    rw [div_eq_mul_inv]
    have h : (P ^ (2 : ℕ))⁻¹ ≤ z := by
      rw [← inv_pow]
      have a : 0 ≤ P⁻¹ := inv_nonneg.mpr P0.le
      have b : P⁻¹ ≤ z := by simpa only [one_div] using pz
      nlinarith only [pow_le_pow_left₀ a b 2, mul_le_of_le_one_left z0 z1]
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) h (inv_nonneg.mpr (sq_nonneg P)) J0
    have s := scoreMoment_nonneg hV 6
    gcongr
  have tailB : tail * R₆₂ ≤ (L * A * R₆₂) * z := by
    nlinarith only [mul_le_mul_of_nonneg_right tailz hR]
  have divides : z ≤ z * B := le_mul_of_one_le_right z0 B1
  have odd' := odd.trans (mul_le_mul_of_nonneg_left divides (show 0 ≤ 4320 * (r : ℝ) * A ^ (2 : ℕ) by positivity))
  have rare' := rare.trans (mul_le_mul_of_nonneg_left divides J0)
  have tail' := tailB.trans (mul_le_mul_of_nonneg_left divides (show 0 ≤ L * A * R₆₂ by positivity))
  dsimp [K]
  nlinarith only [first, odd', rare', tail', mul_nonneg z0 B0]

end Nonlinear
