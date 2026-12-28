module

public import Chord.TiltWeight
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Scalar comparisons for the derivative of the inverse-power primitive. -/

namespace Chord

noncomputable def powerDeficit (d : ℕ) (M : ℝ → ℝ) (s : ℝ) := 1-(M s^d)⁻¹

theorem hasDerivAt_powerDeficit {d : ℕ} {M : ℝ → ℝ} {s v : ℝ}
    (hM : HasDerivAt M v s) (hpos : 0 < M s) :
    HasDerivAt (powerDeficit d M) ((d : ℝ)*v / (M s)^(d+1)) s := by
  have h := (hasDerivAt_const s (1 : ℝ)).sub ((hM.pow d).inv (pow_ne_zero _ hpos.ne'))
  convert h using 1
  · rfl
  · change (d : ℝ)*v / (M s)^(d+1) = 0 - (-((d : ℝ)*(M s)^(d-1)*v)/(M s^d)^2)
    cases d with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ (M s) (n+1), pow_succ (M s) n]
      field_simp
      ring

end Chord
