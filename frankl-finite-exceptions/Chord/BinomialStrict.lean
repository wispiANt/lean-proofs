module

public import Chord.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Strict decrease of the binomial lower tail in its success
parameter when the quota is below the number of trials. -/

namespace Chord

noncomputable def atom (d k : ℕ) (x : ℝ) :=
  (d.choose k : ℝ) * x^k * (1-x)^(d-k)

private theorem atom_succ_deriv (n k : ℕ) (x : ℝ) :
    HasDerivAt (atom (n+1) (k+1))
      ((n+1 : ℕ) * (atom n k x - atom n (k+1) x)) x := by
  have h₁ := (hasDerivAt_id x).pow (k+1)
  have h₂ := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow (n+1-(k+1))
  have h := (h₁.mul h₂).const_mul ((n+1).choose (k+1) : ℝ)
  have hC₁ : ((n+1 : ℕ) : ℝ) * n.choose k =
      ((n+1).choose (k+1) : ℝ) * (k+1 : ℕ) := by exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hC₂ : ((n+1 : ℕ) : ℝ) * n.choose (k+1) =
      ((n+1).choose (k+1) : ℝ) * (n+1-(k+1) : ℕ) := by
    exact_mod_cast (mul_comm (n+1) (n.choose (k+1))).trans (Nat.choose_mul_succ_eq n (k+1))
  convert h using 1
  · funext y
    simp only [atom, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq]
    ring
  · simp only [atom, Pi.sub_apply, Pi.pow_apply, id_eq, Nat.succ_sub_succ_eq_sub,
      mul_one, zero_sub]
    rw [show (n - k - 1) = n - (k+1) by omega]
    have hc₂ : ((n+1 : ℕ) : ℝ) * n.choose (k+1) =
        ((n+1).choose (k+1) : ℝ) * (n-k : ℕ) := by
      simpa only [Nat.succ_sub_succ_eq_sub] using hC₂
    linear_combination
      x^k * (1-x)^(n-k) * hC₁ - x^(k+1) * (1-x)^(n-(k+1)) * hc₂

theorem binCDF_hasDerivAt {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    HasDerivAt (binCDF (n+1) k) (-((n+1 : ℕ) : ℝ) * atom n k x) x := by
  induction k with
  | zero =>
    have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow (n+1)
    convert h using 1
    · funext t
      simp [binCDF]
    · simp [atom]
      ring
  | succ k ih =>
    have h := (ih (by omega)).add (atom_succ_deriv n k x)
    convert h using 1
    · funext y
      simp [binCDF, atom, Finset.sum_range_succ]
    · ring

theorem binCDF_strictAntiOn {d k : ℕ} (hk : k < d) :
    StrictAntiOn (binCDF d k) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hd : k ≤ n := by omega
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · exact (fun x _ => (binCDF_hasDerivAt hd x).continuousAt.continuousWithinAt)
  · intro x hx
    rw [interior_Icc] at hx
    rw [(binCDF_hasDerivAt hd x).deriv]
    have hpos : 0 < atom n k x := by
      unfold atom
      exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hd) (pow_pos hx.1 _))
        (pow_pos (sub_pos.mpr hx.2) _)
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hpos

end Chord
