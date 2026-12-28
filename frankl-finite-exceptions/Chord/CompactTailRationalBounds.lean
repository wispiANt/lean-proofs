module

public import Chord.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! Rational exponential enclosures, including the weighted errors
used when the tail variables scale out a power of the tilt. -/

open Set

namespace Chord

theorem exp_neg_one_le_three_eighths : Real.exp (-1) ≤ 3/8 := by
  have h : (8/3 : ℝ) ≤ Real.exp 1 := by
    have h₀ := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
    norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h₀ ⊢
    exact h₀
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3/8)).mpr (by norm_num; exact h)

theorem exp_neg_le_three_eighths_pow {n : ℕ} {x : ℝ} (hx : (n : ℝ) ≤ x) :
    Real.exp (-x) ≤ (3/8 : ℝ)^n := by
  refine (Real.exp_le_exp.mpr (neg_le_neg hx)).trans ?_
  rw [show -(n : ℝ) = (n : ℝ)*(-1) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_three_eighths _

theorem antitoneOn_pow_mul_exp_neg (k : ℕ) :
    AntitoneOn (fun a : ℝ => a^k*Real.exp (-a)) (Ici (k : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · fun_prop
  · intro a _
    exact (by fun_prop : DifferentiableAt ℝ (fun a => a^k*Real.exp (-a)) a).differentiableWithinAt
  · intro a ha
    have ha' : (k : ℝ) < a := by
      rw [interior_Ici] at ha
      exact mem_Ioi.mp ha
    have h := ((hasDerivAt_id a).pow k).mul (((hasDerivAt_id a).neg).exp)
    simp only [id_eq,mul_one,Pi.neg_apply,Pi.pow_apply] at h
    have he : HasDerivAt (fun a : ℝ => a^k*Real.exp (-a)) _ a := h
    rw [he.deriv]
    cases k with
    | zero => simp [(Real.exp_pos _).le]
    | succ k =>
      simp only [Nat.add_one_sub_one,pow_succ,Nat.cast_succ]
      have ha₀ : 0 ≤ a := (Nat.cast_nonneg (k+1)).trans ha'.le
      have hprod : a^k*Real.exp (-a)*((k : ℝ)+1-a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg ha₀ k) (Real.exp_pos _).le)
          (sub_nonpos.mpr (by simpa only [Nat.cast_succ] using ha'.le))
      linarith only [hprod]

theorem pow_mul_exp_neg_le_rational_tail {k n : ℕ} {a : ℝ} (hkn : k ≤ n)
    (ha : (n : ℝ) ≤ a) :
    a^k*Real.exp (-a) ≤ (n : ℝ)^k*(3/8 : ℝ)^n := by
  have hn : (k : ℝ) ≤ n := by exact_mod_cast hkn
  exact (antitoneOn_pow_mul_exp_neg k hn (hn.trans ha) ha).trans
    (mul_le_mul_of_nonneg_left (exp_neg_le_three_eighths_pow le_rfl) (pow_nonneg (Nat.cast_nonneg _) _))

end Chord
