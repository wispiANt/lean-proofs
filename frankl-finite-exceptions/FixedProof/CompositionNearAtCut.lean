module

public import FixedProof.Scores.Split43a
public import FixedProof.RankDensity
public import FixedProof.CompositionCutGeometry

@[expose] public section

open Finset Last.Sc
open scoped BigOperators

namespace Last

set_option maxHeartbeats 950000 in
/-- The rank-wise share estimates and the reciprocal sample bounds in
Proposition 60 follow from a small fractional clip. -/
theorem Cut.composition_near_at_cut {r n t u d m K L : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (hH : h ≤ 1 / 1000) (hη : 2 * (r : ℝ) * η ≤ 1 / 8)
    (hM : 1000 ≤ (m : ℝ))
    (clip : (((r - 1) * L : ℕ) : ℝ) ≤ (m : ℝ) / (64 * r))
    (fit : (1000 : ℝ) * (((r - 1) * L : ℕ) : ℝ) ≤ m) :
    let B := (r - 1) * L
    let I := IU n m
    let O := OV n m
    let β := 4 * (r : ℝ) / m
    0 < β ∧
    (∀ j : ℤ, |j| ≤ (B : ℤ) → Near I O r |j| K ((d : ℤ) - K) (rankDensityError m h j)) ∧
    (∀ j : ℤ, |j| ≤ (B : ℤ) → 1 ≤ β * ((K : ℝ) + j)) ∧
    (∀ j : ℤ, |j| ≤ (B : ℤ) → 1 ≤ β * (O.card - ((d : ℝ) - K - j))) := by
  intro B I O β
  have r0 : (0 : ℝ) < r := by linarith only [cut.r3]
  have hβ : 0 < β := by dsimp [β]; positivity
  have cardO : O.card = n - m := card_OV cut.mn
  have n0 : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast cut.N0
  have hn : (m : ℝ) ≤ 2 * (n - m : ℕ) := by
    rw [cut.N_cast]
    have a := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - η by linarith only [cut.η1]) cut.m0'.le
    linarith only [a, cut.hN]
  have absJ (j : ℤ) (hj : |j| ≤ (B : ℤ)) : |(j : ℝ)| ≤ B := by exact_mod_cast hj
  refine ⟨hβ, ?_, ?_, ?_⟩
  · intro j hj
    have few : rankDensityError m h j ≤ 1 / 100 := by
      have a : 2 * (|(j : ℝ)| + 1) / (m : ℝ) ≤ 4 / 1000 := by
        rw [div_le_iff₀ cut.m0']
        linarith only [fit, hM, absJ j hj]
      unfold rankDensityError
      linarith only [hH, a]
    obtain ⟨a, b, c, d', e, f⟩ := cut.rank_density_bounds j few
    exact ⟨a, b, c, d', by exact_mod_cast e, by exact_mod_cast f⟩
  · intro j hj
    have sh := (cut.shares (by linarith only [cut.η1])).2.2.2.2.1
    have Kmin : (7 / 8 : ℝ) * (m : ℝ) ≤ (K : ℝ) * r := by
      have low := (le_div_iff₀ cut.m0').mp (show 1 / (r : ℝ) - 2 * η ≤ (K : ℝ) / m by
        linarith only [(abs_le.mp sh).1])
      have z := mul_le_mul_of_nonneg_right low r0.le
      have eq : (1 / (r : ℝ) - 2 * η) * (m : ℝ) * r = (1 - 2 * (r : ℝ) * η) * m := by field_simp <;> ring
      rw [eq] at z
      nlinarith only [z, mul_le_mul_of_nonneg_right hη cut.m0'.le]
    have Bj : (B : ℝ) * r ≤ (m : ℝ) / 64 := by
      have e := (le_div_iff₀ (show 0 < 64 * (r : ℝ) by positivity)).mp clip
      change (B : ℝ) * (64 * (r : ℝ)) ≤ (m : ℝ) at e
      linarith only [e]
    rw [show β * ((K : ℝ) + j) = 4 * (r : ℝ) * ((K : ℝ) + j) / m by dsimp [β]; ring,
      le_div_iff₀ cut.m0']
    nlinarith only [Kmin, Bj, mul_le_mul_of_nonneg_right (abs_le.mp (absJ j hj)).1 r0.le]
  · intro j hj
    have share := (cut.shares (by linarith only [cut.η1])).2.2.2.2.2.1
    have sh : ((d - K : ℕ) : ℝ) / (n - m : ℕ) ≤ 1 / 2 := by
      have z := (abs_le.mp share).2
      have rInv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) cut.r3
      linarith only [z, rInv, cut.η1]
    have sh' := (div_le_iff₀ n0).mp sh
    rw [Nat.cast_sub cut.hKd] at sh'
    rw [show β * ((O.card : ℝ) - ((d : ℝ) - K - j)) =
      4 * (r : ℝ) * ((O.card : ℝ) - ((d : ℝ) - K - j)) / m by dsimp [β]; ring,
      le_div_iff₀ cut.m0', cardO]
    have lb : (m : ℝ) / 8 ≤ (n - m : ℕ) - ((d : ℝ) - K - j) := by
      linarith only [hn, sh', (abs_le.mp (absJ j hj)).1, fit]
    nlinarith only [mul_le_mul_of_nonneg_right lb (show 0 ≤ 4 * (r : ℝ) by positivity),
      mul_le_mul_of_nonneg_right cut.r3 cut.m0'.le]

end Last
