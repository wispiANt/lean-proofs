module

public import MCycles.Six.Integral
public import MCycles.Six.Regular
public import MCycles.Six.Small
public import MCycles.Six.SmallSix

@[expose] public section

/-! # The six-cycle identity and polynomial upper bound -/

namespace SixGap
open Tournament

/-- **The number of 6-cycles of any finite tournament.** Here `s = excess`, `A = signMatrix` and
`M = gram = A Aᵀ`. -/
theorem cycleCount_six_identity {V : Type*} [Fintype V] [DecidableEq V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) :
    384 * (T.cycleCount 6 : ℤ) =
      n ^ 6 - 9 * n ^ 5 + 21 * n ^ 4 - 22 * n ^ 3 + 9 * n
        - (6 * n ^ 3 - 48 * n ^ 2 + 84 * n - 66) * ∑ i, T.excess i ^ 2
        + 21 * (T.gram ^ 2).trace
        - 3 * ∑ i, T.excess i ^ 4
        + 12 * ∑ i, T.excess i ^ 2 * ∑ j, T.signMatrix i j * T.excess j
        + (6 * n - 42) * ∑ i, (∑ j, T.signMatrix i j * T.excess j) ^ 2
        + 3 * (∑ i, T.excess i ^ 2) ^ 2
        - (T.gram ^ 3).trace :=
  six_identity T n hn

open scoped Classical in
/-- Order at least 11: the gap to the polynomial controls `σ` and the deviation of `M`. -/
theorem large_gap {V : Type*} [Fintype V] (T : Tournament V) (h11 : 11 ≤ Fintype.card V) :
    814 * sg (sgn T) + dev (sgn T) ≤
      (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) * (ord V ^ 2 - 6 * ord V + 3)
        - 384 * (T.cycleCount 6 : ℚ) := by
  rw [six_gap]
  exact (sgn_isSkew T).deficit (by unfold ord; exact_mod_cast h11)

/-- **The bound for every tournament, regular or not, of every order `n ≥ 7`, odd or even.** -/
theorem six_cycles_upper {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h7 : 7 ≤ n) :
    384 * (T.cycleCount 6 : ℤ) ≤ (n + 1) * n * (n - 1) * (n - 3) * (n ^ 2 - 6 * n + 3) := by
  classical
  have cases : Fintype.card V = 7 ∨ Fintype.card V = 9 ∨
      (Fintype.card V = 8 ∨ Fintype.card V = 10) ∨ 11 ≤ Fintype.card V := by omega
  rcases cases with h | h | h | h
  · have := six_cycles_seven T h
    rw [hn, h]; norm_num; exact_mod_cast this
  · have := six_cycles_nine T h
    rw [hn, h]; norm_num; exact_mod_cast this
  · have e := (even_small T h).le
    subst hn; simp only [ord] at e; exact_mod_cast e
  · have e := large_gap T h
    have s0 := IsSkew.sg_nonneg (A := sgn T)
    have d0 := IsSkew.dev_nonneg (A := sgn T)
    have e : 384 * (T.cycleCount 6 : ℚ) ≤
      (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) * (ord V ^ 2 - 6 * ord V + 3) := by linarith
    subst hn; simp only [ord] at e; exact_mod_cast e

end SixGap
