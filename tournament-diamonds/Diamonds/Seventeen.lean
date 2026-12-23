module

public import Diamonds.Count
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The tournament on 17 vertices with 702 diamonds, and sanity checks
-/

namespace TournamentDiamonds
open Finset

/-- The sign matrix of `T17` over the integers, for computation. -/
def s17 (i j : Fin 17) : ℤ := if j ∈ out17 i then 1 else if i ∈ out17 j then -1 else 0

theorem q17 : ∑ x, ∑ y, (∑ z, s17 x z * s17 y z) ^ 2 = 5008 := by decide +kernel

theorem T17_count : T17.diamondCount = 702 := by
  have h := diamondCount_of_int T17 s17
    (by
      intro i j
      by_cases h1 : j ∈ out17 i <;> by_cases h2 : i ∈ out17 j <;> simp [sgn, T17, s17, h1, h2]) 17 rfl _ q17
  have : (T17.diamondCount : ℚ) = 702 := by
    push_cast at h; linarith
  exact_mod_cast this

/-! ### Sanity checks -/

theorem conjecturedMax_values : conjecturedMax 1 = 0 ∧ conjecturedMax 5 = 2 ∧
    conjecturedMax 9 = 42 ∧ conjecturedMax 13 = 220 ∧ conjecturedMax 17 = 700 := by
  norm_num [conjecturedMax]

/-- For `n ≡ 1 (mod 4)` the conjectured maximum is a natural number. -/
theorem conjecturedMax_natural (n : ℕ) (h : n % 4 = 1) : ∃ k : ℕ, conjecturedMax n = k := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 4 * j + 1 := ⟨n / 4, by omega⟩
  have key : ∃ k : ℕ, (j : ℚ) * (j + 1) * (4 * j - 1) * (2 * j - 1) = 3 * k := by
    rcases j with _ | j
    · exact ⟨0, by simp⟩
    have d : 3 ∣ (j + 1) * (j + 2) * (4 * j + 3) * (2 * j + 1) := by
      have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rw [Nat.dvd_iff_mod_eq_zero]
      rcases this with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
    obtain ⟨k, hk⟩ := d
    refine ⟨k, ?_⟩
    have := congrArg (Nat.cast (R := ℚ)) hk
    push_cast at this ⊢
    linear_combination this
  obtain ⟨k, hk⟩ := key
  refine ⟨k, ?_⟩
  simp only [conjecturedMax]; push_cast
  linear_combination hk / 3

/-- At `n = 5` both conjectured bounds (at most 2) are true. -/
theorem bound_at_five (E : Set (Set (Fin 5))) (h : IsFF4 E) : (E.ncard : ℚ) ≤ conjecturedMax 5 := by
  have := h.five Set.univ (by rw [Set.ncard_univ]; simp)
  simp only [Set.subset_univ, and_true, Set.setOf_mem_eq] at this
  rw [conjecturedMax_values.2.1]
  rcases this with h | h <;> rw [h] <;> norm_num

/-! ### The two conjectures are false -/

/-- A tournament with too many diamonds refutes both conjectures. -/
theorem refute {n : ℕ} (h : n % 4 = 1) (T : Tournament (Fin n))
    (hT : conjecturedMax n < T.diamondCount) : ¬ Conjecture17 ∧ ¬ Conjecture14Part2 :=
  ⟨fun c => absurd (c n h T) (not_le.mpr hT),
    fun c => absurd (c n h T.diamonds T.isFF4_diamonds) (not_le.mpr hT)⟩

theorem refute17 : ¬ Conjecture17 ∧ ¬ Conjecture14Part2 :=
  refute (by norm_num) T17 (by
    rw [T17_count, conjecturedMax_values.2.2.2.2]; norm_num)

end TournamentDiamonds
