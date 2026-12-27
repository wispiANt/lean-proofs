module

public import CrossBiased.Witness
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

open Real
namespace CrossBiased

theorem fair_bin (m i : ℕ) (hi : i ≤ m) :
    bin m (1/2) i = (m.choose i : ℝ)/2^m := by
  unfold bin atom
  rw [show (1-(1:ℝ)/2) = 1/2 by norm_num,← pow_add,Nat.add_sub_of_le hi,one_div,
    inv_pow,div_eq_mul_inv]

theorem fair_nonneg (m i : ℕ) : 0 ≤ bin m (1/2) i := by
  unfold bin atom
  norm_num
  positivity

theorem fair_central_max {m i : ℕ} (hi : i ≤ m) :
    bin m (1/2) i ≤ bin m (1/2) (m/2) := by
  rw [fair_bin _ _ hi,fair_bin _ _ (by omega)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_middle i m) (by positivity)

theorem wallis_identity (k : ℕ) :
    Wallis.W k * ((2:ℝ)*k+1) * bin (2*k) (1/2) k ^ 2 = 1 := by
  rw [Wallis.W_eq_factorial_ratio,fair_bin _ _ (by omega),
    Nat.cast_choose ℝ (by omega),show 2*k-k = k by omega,
    show 4*k = 2*k*2 by omega,pow_mul]
  have hp : (0 : ℝ) < k.factorial := by positivity
  have hq : (0 : ℝ) < (2*k).factorial := by positivity
  field_simp

theorem even_envelope (k : ℕ) :
    (2:ℝ)*k*bin (2*k) (1/2) k ^ 2 ≤ 2/π ∧
    2/π ≤ (2*(k:ℝ)+1)*bin (2*k) (1/2) k ^ 2 := by
  have e := wallis_identity k
  have h := mul_le_mul_of_nonneg_right (Wallis.W_le k)
    (show 0 ≤ ((2:ℝ)*k+1)*bin (2*k) (1/2) k^2 by positivity)
  have h' := Wallis.le_W k
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h'
  have hu := mul_le_mul_of_nonneg_right h'
    (show 0 ≤ ((2:ℝ)*k+1)*bin (2*k) (1/2) k^2 by positivity)
  have hu' := mul_le_mul_of_nonneg_right
    (show (2:ℝ)*k*(2*k+2) ≤ (2*k+1)^2 by nlinarith)
    (show 0 ≤ π/2 * bin (2*k) (1/2) k^2 by positivity)
  constructor
  · rw [le_div_iff₀ pi_pos]
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2*k+2 by positivity)
    linarith only [hu,hu',congrArg (fun x : ℝ => x*(2*k+2)) e]
  · rw [div_le_iff₀ pi_pos]
    linarith only [e,h]

theorem central_odd (k : ℕ) :
    bin (2*k+1) (1/2) k = bin (2*(k+1)) (1/2) (k+1) := by
  rw [fair_bin _ _ (by omega),fair_bin _ _ (by omega),
    show 2*(k+1) = (2*k+1)+1 by omega,Nat.choose_succ_succ',
    show (2*k+1).choose (k+1) = (2*k+1).choose k by
      simpa only [show 2*k+1-k = k+1 by omega] using
        Nat.choose_symm (show k ≤ 2*k+1 by omega),pow_succ]
  push_cast
  ring

/-- A quantitative estimate for both parities, without Stirling. -/
theorem central_envelope (m : ℕ) :
    m*bin m (1/2) (m/2)^2 ≤ 2/π ∧
    2/π ≤ ((m:ℝ)+2)*bin m (1/2) (m/2)^2 := by
  obtain ⟨k,hk⟩ : ∃ k, m = 2*k ∨ m = 2*k+1 := ⟨m/2,by omega⟩
  rcases hk with rfl|rfl
  · rw [show 2*k/2 = k by omega]
    push_cast
    have h := even_envelope k
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  · rw [show (2*k+1)/2 = k by omega,central_odd]
    push_cast
    have h := even_envelope (k+1)
    push_cast at h
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
end CrossBiased
