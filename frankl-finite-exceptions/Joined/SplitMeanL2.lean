module

public import Mathlib.Tactic
public import Joined.Sampling
public import Joined.SplitParameterErrors

@[expose] public section

open Finset LastTools

namespace Window.Pairs
noncomputable section

/-- The conditional contrast mean in §32.6(1) has the square of the
relative row-size error times the variance of the sampled score. -/
theorem conditional_contrast_mean_L2 {α : Type*} [DecidableEq α]
    (M : Finset α) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (k l : ℕ) (hkl : k+l ≤ M.card) (hM : 2 ≤ M.card)
    (r ε P : ℝ) (hr : 3 ≤ r) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hk : |(k : ℝ)-M.card/r| ≤ ε*(M.card/r))
    (hl : |(l : ℝ)-M.card/r| ≤ ε*(M.card/r)) :
    smean M (k+l) (fun A => (((k : ℝ)-l)/((k : ℝ)+l) * (∑ x ∈ A, c x)/P)^2) ≤
      (2*ε)^2 * (2*((k+l : ℕ) : ℝ)/M.card) * (∑ x ∈ M, c x^2)/P^2 := by
  have hm : (0 : ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  let γ := ((k : ℝ)-l)/((k : ℝ)+l)
  have hγ : |γ| ≤ 2*ε :=
    (split_mean_coefficient_errors r M.card k l ε hr hm hε hε₁ hk hl).1
  let K := ((k+l : ℕ) : ℝ)
  have hk₀ : 0 ≤ K := by dsimp [K]; positivity
  have hk' : K ≤ (M.card : ℝ) := by dsimp [K]; exact_mod_cast hkl
  have hm' : 0 < (M.card : ℝ)-1 := by
    have hh : (2 : ℝ) ≤ M.card := by exact_mod_cast hM
    linarith
  have hcoef : K*((M.card : ℝ)-K)/((M.card : ℝ)*((M.card : ℝ)-1)) ≤
      2*K/M.card := by
    apply (div_le_iff₀ (mul_pos hm hm')).mpr
    have hh : (2 : ℝ) ≤ M.card := by exact_mod_cast hM
    have he : 2*K/(M.card : ℝ)*((M.card : ℝ)*((M.card : ℝ)-1)) = 2*K*((M.card : ℝ)-1) := by
      field_simp
    rw [he]
    nlinarith only [mul_nonneg hk₀ (show 0 ≤ (M.card : ℝ)-2 by linarith), sq_nonneg K]
  have H : γ^2 ≤ (2*ε)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hγ 2
  have hQ : 0 ≤ ∑ x ∈ M, c x^2 := sum_nonneg fun _ _ => sq_nonneg _
  have heq (A : Finset α) :
      (γ*(∑ x ∈ A, c x)/P)^2 = (γ^2/P^2)*(∑ x ∈ A, c x)^2 := by
    simp only [mul_pow, div_eq_mul_inv]
    ring
  change smean M (k+l) (fun A => (γ*(∑ x ∈ A, c x)/P)^2) ≤ _
  simp_rw [heq]
  rw [smean_mul_left, smean_sq hkl hc]
  change (γ^2/P^2)*(K*((M.card : ℝ)-K)/((M.card : ℝ)*((M.card : ℝ)-1)) *
    (∑ x ∈ M, c x^2)) ≤ _
  calc
    _ ≤ ((2*ε)^2/P^2)*(2*K/M.card*(∑ x ∈ M, c x^2)) := by
      apply mul_le_mul (div_le_div_of_nonneg_right H (sq_nonneg P))
        (mul_le_mul_of_nonneg_right hcoef hQ) ?_ (div_nonneg (sq_nonneg _) (sq_nonneg _))
      exact mul_nonneg (div_nonneg (mul_nonneg hk₀ (sub_nonneg.mpr hk'))
        (mul_nonneg hm.le hm'.le)) hQ
    _ = _ := by dsimp [K]; ring

end
end Window.Pairs
