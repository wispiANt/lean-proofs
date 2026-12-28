module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

namespace WindowRanks

/-- Bernoulli probability of the endpoint count, including multiplicity. -/
noncomputable def endpointAtom (m k : ℕ) (p : ℝ) : ℝ :=
  (m.choose k : ℝ) * p^k * (1 - p)^(m - k)

/-- Exact odds cancellation in the conversion step of §22.3(3).
The central Bernoulli factor does not depend on the displaced rank. -/
theorem binomial_odds_conversion (m n K g j : ℕ) (p q : ℝ)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hin : K + j ≤ m) (hout : g ≤ n) (hj : j ≤ g) :
    endpointAtom m (K + j) p * endpointAtom n (g - j) q *
        Real.exp (Real.log ((1 - p) * q / (p * (1 - q))) * j) =
      ((m.choose (K + j) : ℝ) * n.choose (g - j)) *
        (p^K * (1 - p)^(m - K) * (q^g * (1 - q)^(n - g))) := by
  have hp' : 0 < 1 - p := sub_pos.mpr hp.2
  have hq' : 0 < 1 - q := sub_pos.mpr hq.2
  have hodds : 0 < (1 - p) * q / (p * (1 - q)) :=
    div_pos (mul_pos hp' hq.1) (mul_pos hp.1 hq')
  have he : Real.exp (Real.log ((1 - p) * q / (p * (1 - q))) * j) =
      (((1 - p) * q / (p * (1 - q)))^j) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hodds]
  rw [he]
  have h₁ : m - K = m - (K + j) + j := by omega
  have h₂ : n - (g - j) = n - g + j := by omega
  have h₃ : g = g - j + j := by omega
  unfold endpointAtom
  have hqpow : q^g = q^(g - j) * q^j := by
    conv_lhs => rw [h₃]
    rw [pow_add]
  rw [h₁, h₂, hqpow, pow_add p K j, pow_add (1 - q), pow_add (1 - p),
    div_pow, mul_pow, mul_pow]
  field_simp [hp.1.ne', hq'.ne']

end WindowRanks
