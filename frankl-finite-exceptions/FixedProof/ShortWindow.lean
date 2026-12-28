module

public import FixedProof.Step.Defs

@[expose] public section

namespace Last

/-- A short window comparable with the original square-root window, with
enough room for Proposition 37's transition-width lower bound. -/
theorem short_window {r m S D : ℕ} {h : ℝ} (hr : 3 ≤ r) (h0 : 0 ≤ h)
    (hP : h * √(m : ℝ) ≤ 1) (big : 4 * ((r - 1 : ℕ) : ℝ) ≤ √(m : ℝ))
    (size : 4 * ((r - 1 : ℕ) : ℝ) * (D * S : ℕ) ≤ √(m : ℝ)) :
    ∃ J : ℕ, 0 < J ∧ D * S ≤ J ∧ J ≤ ⌊√(m : ℝ)⌋₊ ∧
      √(m : ℝ) / (4 * ((r - 1 : ℕ) : ℝ)) ≤ J ∧
      (((r - 1) * J : ℕ) : ℝ) * HH h m ≤ 1 := by
  let b : ℝ := ((r - 1 : ℕ) : ℝ)
  let P := √(m : ℝ)
  have b2 : 2 ≤ b := by unfold b; exact_mod_cast (show 2 ≤ r - 1 by omega)
  have b0 : 0 < b := by linarith
  have P0 : 0 < P := by change 4 * b ≤ P at big; linarith
  let x := P / (2 * b)
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  let J := ⌊x⌋₊
  have upper : (J : ℝ) ≤ x := Nat.floor_le x0
  have lower : x < (J : ℝ) + 1 := Nat.lt_floor_add_one x
  have x2 : 2 ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ (by positivity)]
    linarith only [big]
  have Jlo : P / (4 * b) ≤ J := by
    have hx : P / (4 * b) = x / 2 := by dsimp [x]; field_simp; ring
    rw [hx]
    linarith
  have Jpos : (0 : ℝ) < J := (div_pos P0 (by positivity)).trans_le Jlo
  have Jmin : ((D * S : ℕ) : ℝ) ≤ P / (4 * b) := by
    rw [le_div_iff₀ (by positivity)]
    change 4 * b * ((D * S : ℕ) : ℝ) ≤ P at size
    linarith only [size]
  have Jmax : (J : ℝ) ≤ P := by
    refine upper.trans ?_
    dsimp [x]
    exact div_le_self P0.le (by linarith)
  refine ⟨J, by exact_mod_cast Jpos, by exact_mod_cast Jmin.trans Jlo,
    (Nat.le_floor_iff P0.le).mpr Jmax, Jlo, ?_⟩
  change (((r - 1) * J : ℕ) : ℝ) * (h + 1 / P) ≤ 1
  rw [Nat.cast_mul]
  change (b * J) * (h + 1 / P) ≤ 1
  have hJ : b * J ≤ P / 2 := by
    dsimp [x] at upper
    rw [le_div_iff₀ (by positivity)] at upper
    linarith only [upper]
  calc
    _ ≤ P / 2 * (h + 1 / P) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = (h * P + 1) / 2 := by field_simp
    _ ≤ 1 := by linarith only [hP]

end Last
