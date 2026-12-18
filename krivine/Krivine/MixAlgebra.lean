module
public import Krivine.MixPair

@[expose] public section

noncomputable section
namespace Krivine.Mix
open PowerSeries Finset

lemma product (x y : ℝ) (n : ℕ) :
    (∏ j ∈ range n, (x + 2 * (j:ℝ))*(y + 2 * (j:ℝ))) =
      4^n * rise (x/2) n * rise (y/2) n := by
  unfold rise
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, pow_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    ring

lemma factorial (n : ℕ) :
    ((2*n+1).factorial : ℝ) = 4^n * rise (1/2) n * n.factorial * (2*n+1:ℝ) := by
  unfold rise
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega,
      Nat.factorial_succ, Nat.factorial_succ (2*n+1), Nat.factorial_succ n,
      Nat.cast_mul, Nat.cast_mul, ih, pow_succ, ascPochhammer_succ_eval]
    push_cast
    ring

lemma cast_rise (n : ℕ) :
    ((rise (1/2) n : ℝ):ℂ) = (ascPochhammer ℂ n).eval (2⁻¹) := by
  unfold rise
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]
    simp

def scale (k : ℕ) : ℝ :=
  if k % 2 = 1 then rise (1/2) (k/2) / ((k/2).factorial:ℝ) / k else 0

lemma atom_coeff (t : ℝ) (k : ℕ) :
    coeff k (Probe.F (t : ℂ)) = ((t^(k/2) * scale k : ℝ):ℂ) := by
  rw [Probe.F, coeff_mk, scale]
  split
  · push_cast
    rw [cast_rise]
    ring
  · simp

lemma forward_coeff (x y : ℝ) (k : ℕ) :
    coeff k (f x y) = (limitMoment x (k/2) * limitMoment y (k/2)) * scale k := by
  unfold f scale limitMoment
  rw [coeff_mk]
  split
  · next h =>
    obtain ⟨n, rfl⟩ : ∃ n, k = 2*n+1 := ⟨k/2, by omega⟩
    rw [show (2*n+1)/2 = n by omega, product, factorial]
    have hp := (rise_pos (a := 1/2) (by norm_num) n).ne'
    push_cast
    generalize rise (1/2) n = r at *
    field_simp [Nat.factorial_ne_zero]
  · simp

theorem endpoint : (f 1 1).map Complex.ofRealHom = Probe.F 1 := by
  ext k
  have hu : limitMoment 1 (k/2) = 1 := div_self (rise_pos (a := 1/2) (by norm_num) _).ne'
  have ht := atom_coeff 1 k
  rw [Complex.ofReal_one, one_pow, one_mul] at ht
  rw [coeff_map, forward_coeff, hu, one_mul, one_mul, ht]
  rfl

end Krivine.Mix
