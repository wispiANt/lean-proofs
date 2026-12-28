module

public import FixedProof.CutLongWindow
public import FixedProof.Last.Cutoff
public import FixedProof.Scale

@[expose] public section

open Finset

namespace Last

set_option maxHeartbeats 1300000 in
/-- The long-clip atom lower bound keeps the exact Gaussian quadratic
coefficient. The cut-width drift and the cubic remainder cost only
a constant and a linear exponential loss on the normalized scale. -/
theorem Cut.long_rank_gaussian_lower {r n t u d m K L : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (small : h * √(m : ℝ) ≤ 1)
    (fit : (((r - 1) * L : ℕ) : ℝ) ≤ (m : ℝ) / (64 * r))
    (cubic : (((r - 1) * L : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) ^ 2)
    (frame : Frame r n t u d m K L) (j : ℤ)
    (hj : j ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ)) :
    let y := (j : ℝ) / √(m : ℝ)
    let C := 500 * (r : ℝ) ^ 2
    weight n d m K * (Real.exp (-C) * Curved.weight (lam r n m) y *
        Real.exp (-(4 * (r : ℝ) + C) * |y|)) ≤ weight n d m (rank K j) := by
  intro y C
  let B : ℕ := (r - 1) * L
  have lb : L ≤ B := by
    have hr := cut.hr
    simpa [B] using Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
  have absJ : j.natAbs ≤ B := by
    have ⟨lo, hi⟩ := mem_Ioc.mp hj
    omega
  have r0 : (0 : ℝ) < r := by linarith only [cut.r3]
  have M0 := cut.m0'
  have P0 := cut.P0
  let q : ℕ := j.natAbs
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have qRoom : (q : ℝ) ≤ m / (16 * r) := by
    have a : (q : ℝ) ≤ B := by exact_mod_cast absJ
    refine (a.trans fit).trans ?_
    exact div_le_div_of_nonneg_left M0.le (by positivity) (by linarith)
  have qK : q ≤ K := by
    have := frame.hK
    have r' := frame.hr
    have one : B ≤ (r + 2) * (B + r) := by
      have w := Nat.mul_le_mul_right (B + r) (show 1 ≤ r + 2 by omega)
      omega
    exact absJ.trans (one.trans (show (r + 2) * (B + r) ≤ K from frame.hK))
  have powB : (q : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact (pow_le_pow_left₀ q0 (by exact_mod_cast absJ) 3).trans cubic
  have yEq : |y| = (q : ℝ) / √(m : ℝ) := by
    change |(j : ℝ) / √(m : ℝ)| = _
    rw [abs_div, abs_of_pos P0]
    congr 1
    by_cases hj : 0 ≤ j
    · have e := Int.natAbs_of_nonneg hj
      rw [abs_of_nonneg (by exact_mod_cast hj)]
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) e.symm
    · have h' : j ≤ 0 := by omega
      have e := Int.ofNat_natAbs_of_nonpos h'
      rw [abs_of_nonpos (by exact_mod_cast h')]
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℝ) e.symm
  have scale : h * (q : ℝ) ≤ |y| := by
    rw [yEq, le_div_iff₀ P0]
    nlinarith only [mul_le_mul_of_nonneg_right small q0]
  have eta : η * h * (q : ℝ) ≤ |y| := by
    calc
      _ ≤ h * (q : ℝ) := by
        have h' := mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith only [cut.η1])
          (mul_nonneg cut.hh.le q0)
        nlinarith only [h']
      _ ≤ _ := scale
  have linear : 2 * h * (q : ℝ) / v r ≤ 4 * (r : ℝ) * |y| := by
    have hh := Last.v_inv_le cut.r3
    calc
      _ = 2 * (h * q) * (1 / v r) := by ring
      _ ≤ 2 * |y| * (2 * r) :=
        mul_le_mul (mul_le_mul_of_nonneg_left scale (by norm_num)) hh
          (one_div_nonneg.mpr (Last.v_pos cut.r3).le) (by positivity)
      _ = _ := by ring
  have quad : lam r n m * y ^ 2 / 2 = lam r n m * (q : ℝ) ^ 2 / (2 * m) := by
    rw [← sq_abs y, yEq, div_pow, Real.sq_sqrt M0.le]
    ring
  have rem : C * (η * h * (q : ℝ) + (q : ℝ) ^ 3 / (m : ℝ) ^ 2) ≤ C * (|y| + 1) :=
    mul_le_mul_of_nonneg_left (add_le_add eta powB) (by dsimp [C]; positivity)
  have w0 := cut.W0
  have wj : 0 < weight n d m (rank K j) := by
    by_cases j0 : 0 ≤ j
    · have eq : rank K j = K + q := by rw [← rank_nat, show (q : ℤ) = j from Int.natAbs_of_nonneg j0]
      rw [eq]
      have g := cut.log_up qRoom
      exact weight_pos cut.hdm g.1 g.2.1
    · have eq : rank K j = K - q := by
        rw [← rank_neg, show (q : ℤ) = -j from Int.ofNat_natAbs_of_nonpos (by omega), neg_neg]
      rw [eq]
      have hk := cut.hKd
      have hm := cut.hm
      have hK : K ≤ m := (Nat.le_mul_of_pos_left K (show 0 < r by have := cut.hr; omega)).trans (by omega)
      exact weight_pos cut.hdm (by omega) (by omega)
  have logs :
      Real.log (weight n d m K) - C - lam r n m * y ^ 2 / 2 - (4 * r + C) * |y| ≤
        Real.log (weight n d m (rank K j)) := by
    rw [quad]
    by_cases j0 : 0 ≤ j
    · have eq : rank K j = K + q := by rw [← rank_nat, show (q : ℤ) = j from Int.natAbs_of_nonneg j0]
      rw [eq]
      have low := (abs_le.mp (cut.log_up qRoom).2.2).1
      have a : 0 ≤ 2 * h * (q : ℝ) / v r := by have := cut.hh; have := Last.v_pos cut.r3; positivity
      nlinarith only [low, rem, linear, a]
    · have eq : rank K j = K - q := by
        rw [← rank_neg, show (q : ℤ) = -j from Int.ofNat_natAbs_of_nonpos (by omega), neg_neg]
      rw [eq]
      have low := (abs_le.mp (cut.log_down qRoom qK)).1
      nlinarith only [low, rem, linear]
  have bound := Real.exp_le_exp.mpr logs
  rw [Real.exp_log wj, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log w0] at bound
  unfold Curved.weight
  rw [show -(lam r n m * y ^ 2 / 2) = -lam r n m * y ^ 2 / 2 by ring] at bound
  simpa only [mul_assoc, neg_mul] using bound

end Last
