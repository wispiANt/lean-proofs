module

public import Mathlib.Tactic
public import Joined.Sampling
public import Joined.SplitParameterErrors

@[expose] public section

open Finset LastTools

namespace Window.Pairs
noncomputable section

/-- The conditional partner mean of §32.6(1) is approximated by the
central regression coefficient in absolute L². -/
theorem conditional_partner_mean_L2 {α : Type*} [DecidableEq α]
    (M : Finset α) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (k l : ℕ) (hk : k ≤ M.card) (hM : 2 ≤ M.card)
    (r ε P : ℝ) (hr : 3 ≤ r) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hsize₁ : |(k : ℝ)-M.card/r| ≤ ε*(M.card/r))
    (hsize₂ : |(l : ℝ)-M.card/r| ≤ ε*(M.card/r)) :
    smean M k
      (fun A => ((-(l : ℝ)/((M.card : ℝ)-k) + 1/(r-1)) * (∑ x ∈ A, c x)/P)^2) ≤
      (2*ε/(r-1))^2 * (2*(k : ℝ)/M.card) * (∑ x ∈ M, c x^2)/P^2 := by
  have hm : (0 : ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  let γ := -(l : ℝ)/((M.card : ℝ)-k) + 1/(r-1)
  have hγ : |γ| ≤ 2*ε/(r-1) := by
    have h := (split_mean_coefficient_errors r M.card k l ε hr hm hε hε₁ hsize₁ hsize₂).2
    rw [show γ = -((l : ℝ)/((M.card : ℝ)-k)-1/(r-1)) by dsimp [γ]; ring, abs_neg]
    exact h
  have hm' : 0 < (M.card : ℝ)-1 := by
    have hh : (2 : ℝ) ≤ M.card := by exact_mod_cast hM
    linarith
  have hk' : (k : ℝ) ≤ M.card := by exact_mod_cast hk
  have hcoef : (k : ℝ)*((M.card : ℝ)-k)/((M.card : ℝ)*((M.card : ℝ)-1)) ≤
      2*(k : ℝ)/M.card := by
    apply (div_le_iff₀ (mul_pos hm hm')).mpr
    have hh : (2 : ℝ) ≤ M.card := by exact_mod_cast hM
    have he : 2*(k:ℝ)/(M.card : ℝ)*((M.card : ℝ)*((M.card : ℝ)-1)) = 2*(k:ℝ)*((M.card : ℝ)-1) := by
      field_simp
    rw [he]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
      (show 0 ≤ (M.card : ℝ)-2 by linarith), sq_nonneg (k:ℝ)]
  have H : γ^2 ≤ (2*ε/(r-1))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hγ 2
  have hQ : 0 ≤ ∑ x ∈ M, c x^2 := sum_nonneg fun _ _ => sq_nonneg _
  have heq (A : Finset α) :
      (γ*(∑ x ∈ A, c x)/P)^2 = (γ^2/P^2)*(∑ x ∈ A, c x)^2 := by
    simp only [mul_pow, div_eq_mul_inv]
    ring
  change smean M k (fun A => (γ*(∑ x ∈ A, c x)/P)^2) ≤ _
  simp_rw [heq]
  rw [smean_mul_left, smean_sq hk hc]
  calc
    _ ≤ ((2*ε/(r-1))^2/P^2)*(2*(k:ℝ)/M.card*(∑ x ∈ M, c x^2)) := by
      apply mul_le_mul (div_le_div_of_nonneg_right H (sq_nonneg P))
        (mul_le_mul_of_nonneg_right hcoef hQ) ?_ (div_nonneg (sq_nonneg _) (sq_nonneg _))
      exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hk'))
        (mul_nonneg hm.le hm'.le)) hQ
    _ = _ := by ring

end
end Window.Pairs
