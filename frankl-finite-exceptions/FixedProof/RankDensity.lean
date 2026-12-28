module

public import FixedProof.Step.Width
public import FixedProof.Scores.Bridge

@[expose] public section

open Finset

namespace Last

/-- The error for Proposition 60's rank-by-rank near-density input.
Using `|j|` here keeps the error small on the ranks that contribute to
the weighted partner estimate. -/
noncomputable def rankDensityError (m : ℕ) (h : ℝ) (j : ℤ) : ℝ :=
  2 * h + 2 * (|(j : ℝ)| + 1) / m

set_option maxHeartbeats 800000 in
theorem Cut.rank_density_bounds {r n t u d m K : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (c : Cut r n t u d m K h η F) (j : ℤ)
    (small : rankDensityError m h j ≤ 1 / 100) :
    let ε := rankDensityError m h j
    0 ≤ ε ∧ ε ≤ 1 / 100 ∧
    1 ≤ ε * (IU n m).card ∧ 1 ≤ ε * (OV n m).card ∧
    |(K : ℝ) - (IU n m).card / r| + |(j : ℝ)| ≤ ε * (IU n m).card ∧
    |(d : ℝ) - K - (OV n m).card / r| + |(j : ℝ)| ≤ ε * (OV n m).card := by
  dsimp only
  have nm : m ≤ n := by have := c.hdm; omega
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by have := c.hr; omega)
  have M0 : (0 : ℝ) < m := c.m0'
  have hN := c.hN
  let N := (n : ℝ) - m
  have ηh : (1 / 2 : ℝ) ≤ 1 - η := by linarith only [c.η1]
  have mN : (m : ℝ) ≤ 2 * N := by
    have e := mul_le_mul_of_nonneg_right ηh M0.le
    dsimp [N]
    linarith
  have N0 : 0 < N := by linarith only [M0, mN]
  have ci : (IU n m).card = m := by unfold IU; exact card_inside nm
  have co : (OV n m).card = n - m := by unfold OV; rw [card_compl, Fintype.card_fin, card_inside nm]
  rw [ci, co, Nat.cast_sub nm]
  change _ ∧ _ ∧ 1 ≤ rankDensityError m h j * m ∧
    1 ≤ rankDensityError m h j * N ∧
    |(K : ℝ) - m / r| + |(j : ℝ)| ≤ rankDensityError m h j * m ∧
    |(d : ℝ) - K - N / r| + |(j : ℝ)| ≤ rankDensityError m h j * N
  have η1 : η ≤ 1 := by linarith only [c.η1]
  have rh : 0 ≤ (r : ℝ) * h := mul_nonneg r0.le c.hh.le
  have ηrh := mul_le_mul_of_nonneg_right η1 rh
  have tbound : (t : ℝ) / m ≤ 2 * ((r : ℝ) * h) := by
    have e := (abs_le.mp c.tm).2
    linarith only [e, ηrh]
  have utbound : ((t : ℝ) + u) / N ≤ 2 * ((r : ℝ) * h) := by
    have e := (abs_le.mp c.tN).2
    change ((t : ℝ) + u) / N - (r : ℝ) * h ≤ η * ((r : ℝ) * h) at e
    linarith only [e, ηrh]
  have mEq : (m : ℝ) = t + r * K := by exact_mod_cast c.hm
  have nEq : (u : ℝ) + n = r * d := by exact_mod_cast c.hu
  have eK : (K : ℝ) - m / r = - t / r := by
    rw [sub_div' r0.ne']
    congr 1
    linarith only [mEq]
  have eE : (d : ℝ) - K - N / r = ((t : ℝ) + u) / r := by
    rw [sub_div' r0.ne']
    congr 1
    dsimp [N]
    linarith only [mEq, nEq]
  have ti : (t : ℝ) / r ≤ 2 * h * m := by
    apply (div_le_iff₀ r0).mpr
    have e := (div_le_iff₀ M0).mp tbound
    convert e using 1; ring
  have to' : ((t : ℝ) + u) / r ≤ 2 * h * N := by
    apply (div_le_iff₀ r0).mpr
    have e := (div_le_iff₀ N0).mp utbound
    convert e using 1; ring
  have ε0 : 0 ≤ rankDensityError m h j := by unfold rankDensityError; have := c.hh; positivity
  have hi : rankDensityError m h j * m = 2 * h * m + 2 * (|(j : ℝ)| + 1) := by
    unfold rankDensityError
    rw [add_mul, div_mul_cancel₀ _ M0.ne']
  have ho : 2 * h * N + (|(j : ℝ)| + 1) ≤ rankDensityError m h j * N := by
    have e : |(j : ℝ)| + 1 ≤ (2 * (|(j : ℝ)| + 1) / m) * N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ M0]
      nlinarith only [mul_le_mul_of_nonneg_left mN (by positivity : 0 ≤ |(j : ℝ)| + 1)]
    unfold rankDensityError
    rw [add_mul]
    linarith
  refine ⟨ε0, small, ?_, ?_, ?_, ?_⟩
  · rw [hi]
    linarith only [mul_nonneg (by linarith only [c.hh] : 0 ≤ 2 * h) M0.le, abs_nonneg (j : ℝ)]
  · linarith only [ho, mul_nonneg (by linarith only [c.hh] : 0 ≤ 2 * h) N0.le, abs_nonneg (j : ℝ)]
  · rw [eK, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg t)) r0.le), neg_div, neg_neg, hi]
    linarith only [ti, abs_nonneg (j : ℝ)]
  · rw [eE, abs_of_nonneg (by positivity)]
    linarith only [to', ho]

end Last
