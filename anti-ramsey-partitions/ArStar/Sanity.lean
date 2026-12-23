module

public import ArStar.Final
public import ArStar.Lower

@[expose] public section

/-! The question in terms of `ar*`, and checks of the definitions. -/

namespace ArStar

open Finset

lemma ceil_half (r : ℕ) : ⌈(r : ℚ) / 2⌉₊ = (r + 1) / 2 := by
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · rw [show ((2 * m : ℕ) : ℚ) / 2 = (m : ℕ) by push_cast; ring, Nat.ceil_natCast]; omega
  · rw [Nat.ceil_eq_iff (by omega)]
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    push_cast
    constructor <;> linarith

theorem arStar_le {r : ℕ} (hr : 5 ≤ r) : arStar r ≤ (r - 1).choose ((r + 1) / 2) + cZ ((r + 1) / 2) := by
  obtain ⟨f, h1, h2⟩ := exists_arStar r
  rw [← h2]
  have h := bound_all hr f (good_of_not_rainbow h1)
  exact h

/-- `c(1) = 0`: there are no nonzero residues. -/
theorem cZ_one : cZ 1 = 0 := by
  have := cZ_le_half (m := 1) one_pos
  omega

theorem cZ_three : cZ 3 = 1 :=
  le_antisymm (cZ_le_half (by norm_num)) (one_le_cZ (by norm_num))

theorem cZ_four : cZ 4 = 2 :=
  le_antisymm (cZ_le_half (by norm_num)) (two_le_cZ (by norm_num))

theorem cZ_five : cZ 5 = 2 :=
  le_antisymm (cZ_le_half (by norm_num)) (two_le_cZ (by norm_num))

/-- Small values. -/
theorem arStar_values : arStar 5 = 5 ∧ arStar 6 = 11 ∧ arStar 7 = 17 ∧ arStar 8 = 37 ∧ arStar 9 = 58 := by
  have key : ∀ r, 5 ≤ r → arStar r = (r - 1).choose ((r + 1) / 2) + cZ ((r + 1) / 2) := fun r hr =>
    le_antisymm (arStar_le hr) (arStar_ge (by omega))
  have h5 := key 5 (by norm_num)
  have h6 := key 6 (by norm_num)
  have h7 := key 7 (by norm_num)
  have h8 := key 8 (by norm_num)
  have h9 := key 9 (by norm_num)
  norm_num [cZ_three, cZ_four, cZ_five, Nat.choose] at h5 h6 h7 h8 h9
  exact ⟨h5, h6, h7, h8, h9⟩

/-- `c(m)` is attained for every `m ≥ 1`. -/
theorem cZ_attained {m : ℕ} (hm : 0 < m) :
    ∃ φ : ZMod m → ℕ, ¬ HasRainbowZeroSum φ ∧ (φ '' {x | x ≠ 0}).ncard = cZ m := exists_cZ hm

end ArStar
