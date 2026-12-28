module

public import Joined.RoundingPrefixExpectations
public import Joined.RoundingTerminalExchange
public import Joined.RoundingTerminalResidual

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The exchange sum of the terminal residual has norm linear
in the population size, controlled by the field deviation and
the linear slice energy. -/
theorem rounding_residual_exchange_bound {n m k l : ℕ} {J : Type*} [Fintype J]
    (F : J → Row n → Row m → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (c : Fin n → ℝ) (hc : ∑ x, c x = 0) (B : Row m → ℝ)
    (K : ℝ) (d : J → ℝ)
    (hF : ∀ j, Real.sqrt (𝔼 V ∈ slice m l, 𝔼 U ∈ slice n k,
      (hiddenExchangeSum (fun X => F j X V) U)^2) ≤ K*d j)
    (hV : (slice m l).Nonempty) :
    let G (U : Row n) (V : Row m) := (∑ j, F j U V)-B V-s*score c U
    Real.sqrt (𝔼 V ∈ slice m l, 𝔼 U ∈ slice n k, (hiddenExchangeSum (fun X => G X V) U)^2) ≤
      K*(∑ j, d j)+2*(n : ℝ)*s*Real.sqrt (𝔼 U ∈ slice n k, (score c U)^2) := by
  classical
  intro G
  let X (j : Option J) (V : Row m) (U : Row n) : ℝ := j.elim
    (2*(n : ℝ)*s*score c U) (fun j => hiddenExchangeSum (fun Y => F j Y V) U)
  have hX (U : Row n) (V : Row m) :
      hiddenExchangeSum (fun Y => G Y V) U = ∑ j, X j V U := by
    simp only [G,X,Fintype.sum_option,Option.elim_none,Option.elim_some]
    rw [rounding_residual_exchange_sum _ s (B V) c hc U]
    ring
  simp only [hX]
  refine (rounding_slice_product_norm_sum (k := l) (l := k) X).trans ?_
  simp only [Fintype.sum_option,X,Option.elim_none,Option.elim_some,expect_const hV,mul_sum]
  rw [add_comm]
  apply add_le_add (sum_le_sum fun j _ => hF j)
  simp only [show ∀ U : Row n, (2*(n : ℝ)*s*score c U)^2 = (2*(n : ℝ)*s)^2*(score c U)^2
    from fun U => mul_pow _ _ _,← mul_expect,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (show 0 ≤ 2*(n : ℝ)*s by positivity)] <;> exact le_rfl

/-- The square-root norm of a centered score on its slice is
bounded by the sampling fraction times its coefficient energy. -/
theorem rounding_centered_slice_score_energy {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (c : Fin n → ℝ) (hc : ∑ x,c x = 0) :
    (𝔼 U ∈ slice n k, (score c U)^2) ≤ ((k : ℝ)/n)*(∑ x, (c x)^2) := by
  rw [show (𝔼 U ∈ slice n k, (score c U)^2) =
      ((k : ℝ)/n)*(1-((k : ℝ)-1)/((n : ℝ)-1))*(∑ x, (c x)^2) from
    slice_centered_sum_square_mean hk hn c hc]
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hk.trans hn
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
    (sub_le_self _ (div_nonneg (by linarith) (by linarith)))

end WindowRanks
