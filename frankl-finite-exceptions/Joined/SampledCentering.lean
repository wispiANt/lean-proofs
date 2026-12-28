module

public import Joined.SampledSquares

@[expose] public section

open Finset LastTools

namespace Window.Pairs
noncomputable section

/-- In §32.6(1), replacing the raw sample square sum by the centered
sample square sum adds a fourth-moment cost divided by the squared
sample size. This is an absolute mean-square estimate. -/
theorem centered_sample_square_L2 {α : Type*} [DecidableEq α]
    (M : Finset α) (k : ℕ) (hk : k ≤ M.card) (hM : 2 ≤ M.card) (hk₀ : 0 < k)
    (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (L : ℝ) (hL : 0 ≤ L) (hcoeff : ∀ x ∈ M, |c x| ≤ L) :
    let V := (k : ℝ) / M.card * ∑ x ∈ M, c x^2
    smean M k (fun A => ((∑ x ∈ A, (c x - labelAverage A c)^2) - V)^2) ≤
      4*V*L^2 + 80644*Real.exp 4*(V^2+V*L^2)/(k : ℝ)^2 := by
  intro V
  let S (X : Finset α) := ∑ x ∈ X, c x
  let T (X : Finset α) := ∑ x ∈ X, c x^2
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk₀
  have hV : 0 ≤ V := mul_nonneg (by positivity) (sum_nonneg fun x _ => sq_nonneg (c x))
  have hcenter (X : Finset α) (hX : X.card = k) :
      (∑ x ∈ X, (c x - labelAverage X c)^2) = T X - (S X)^2/k := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
      nsmul_eq_mul, hX, labelAverage]
    change T X - (∑ x ∈ X, 2*c x*(S X/k)) + (k : ℝ)*(S X/k)^2 = _
    rw [← sum_mul, ← mul_sum]
    change T X - 2*S X*(S X/k) + (k : ℝ)*(S X/k)^2 = _
    field_simp
    ring
  have H₁ : smean M k (fun X => (T X - V)^2) ≤ 2*V*L^2 := by
    have H := sample_square_sum_variance M k hk hM c L hL hcoeff
    convert H using 1
    ring
  have H₂ : smean M k (fun X => (S X)^4) ≤ momC 4 * (V^2+V*L^2) := by
    have H := smean_abs_rpow hk hc hL hcoeff (s := 4) (by norm_num)
    change smean M k (fun X => |S X| ^ (4 : ℝ)) ≤ _ at H
    have hpow (z : ℝ) : |z| ^ (4 : ℝ) = z^4 := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      calc
        _ = (|z|^2)^2 := by ring
        _ = _ := by rw [sq_abs]; ring
    simp_rw [hpow] at H
    have hroot : √V ^ (4 : ℝ) = V^2 := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2*2 by norm_num, pow_mul, Real.sq_sqrt hV]
    change smean M k (fun X => (S X)^4) ≤ momC 4 * (√V^(4:ℝ) + V*L^((4:ℝ)-2)) at H
    rw [hroot, show (4:ℝ)-2 = 2 by norm_num, Real.rpow_two] at H
    exact H
  calc
    _ ≤ smean M k (fun X => 2*(T X - V)^2 + (2/(k : ℝ)^2)*(S X)^4) := by
      apply smean_mono
      intro X _ hX
      rw [hcenter X hX]
      have h := sq_nonneg ((T X-V)+(S X)^2/k)
      have he : (2/(k:ℝ)^2)*(S X)^4 = 2*((S X)^2/k)^2 := by field_simp
      rw [he]
      nlinarith only [h]
    _ = 2*smean M k (fun X => (T X-V)^2) + (2/(k:ℝ)^2)*smean M k (fun X => (S X)^4) := by
      rw [smean_add, smean_mul_left, smean_mul_left]
    _ ≤ _ := by
      calc
        _ ≤ 2*(2*V*L^2)+(2/(k:ℝ)^2)*(momC 4*(V^2+V*L^2)) :=
          add_le_add (mul_le_mul_of_nonneg_left H₁ (by norm_num))
            (mul_le_mul_of_nonneg_left H₂ (by positivity))
        _ = _ := by
          have hc₄ : momC 4 = 40322 * Real.exp 4 := by norm_num [momC, Nat.factorial]
          rw [hc₄]
          ring

end
end Window.Pairs
