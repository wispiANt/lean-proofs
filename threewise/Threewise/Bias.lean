module

public import Threewise.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public noncomputable section
namespace Threewise
open scoped BigOperators

private def bitSign (a : ZMod 2) : ℝ := if a = 1 then 1 else -1

private theorem exp_sign_bound (n : ℕ) (t : ℝ) :
    (𝔼 x : Cube n, Real.exp (t * ∑ j, bitSign (x j))) ≤ Real.exp (n * (t^2 / 2)) := by
  have he : (∑ a : ZMod 2, Real.exp (t * bitSign a)) / 2 = Real.cosh t := by
    have hu : (Finset.univ : Finset (ZMod 2)) = {1, 0} := by decide
    rw [hu, Real.cosh_eq]
    simp [bitSign]
  rw [Fintype.expect_eq_sum_div_card, Real.exp_nat_mul]
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => ZMod 2)
    (fun _ a => Real.exp (t * bitSign a))]
  simp only [Cube, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [← div_pow, he]
  exact pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _

theorem bias_bound {n : ℕ} {A : Family n} (ha : 0 < dens A)
    (hr : ∀ i j, bias A i = bias A j) (i : Fin n) :
    (n : ℝ) * (bias A i)^2 ≤ 2 * (-Real.log (dens A)) := by
  let t := bias A i
  let S := fun x : Cube n => ∑ j, bitSign (x j)
  let b := (n : ℝ) * (t^2 / 2)
  let c := Real.log (dens A) - b + 1
  have hS : (𝔼 x, mu A x * S x) = n * t := by
    simp only [S, Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    have h (j : Fin n) : (𝔼 x, mu A x * bitSign (x j)) = t := hr j i
    simp [h]
  have hm : (𝔼 x, mu A x) = 1 := by
    unfold mu
    rw [← Finset.expect_div]
    exact div_self ha.ne'
  have hle (x : Cube n) :
      t * (mu A x * S x) + c * mu A x ≤ Real.exp (t * S x) / Real.exp b := by
    by_cases hx : x ∈ A
    · have he := Real.add_one_le_exp (Real.log (dens A) + (t * S x - b))
      rw [Real.exp_add, Real.exp_log ha, Real.exp_sub] at he
      simp only [mu, ind, ite_eq_left hx]
      calc
        _ = (Real.log (dens A) + (t * S x - b) + 1) / dens A := by unfold c; ring
        _ ≤ _ := (div_le_iff₀ ha).mpr (by rw [mul_comm (dens A)] at he; exact he)
    · simp only [mu, ind, ite_eq_right hx, zero_div, zero_mul, mul_zero, add_zero]
      positivity
  have h : (𝔼 x, (t * (mu A x * S x) + c * mu A x)) ≤ 1 := by
    apply (Finset.expect_le_expect (fun x _ => hle x)).trans
    rw [← Finset.expect_div, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact exp_sign_bound n t
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, hm, hS] at h
  unfold c b t at h
  linarith

end Threewise
