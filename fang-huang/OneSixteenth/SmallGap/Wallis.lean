module
public import OneSixteenth.SmallGap.ThinRed
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section


/-! The binomial expansion at integer `m`:
`(1/π) ∫₀^π P_m(sin² t) dt = amp(m)`, where `P_m(s) = (1 - (1 - p s)^m)/s` as a polynomial.
With it fact (B) is reduced to `ThinIntegral'`. -/
namespace FangHuang
namespace SG
open Finset Real

/-- `P_m(s) = Σ_{k=1}^m (-1)^{k+1} C(m,k) p^k s^{k-1} = (1 - (1-ps)^m)/s`. -/
noncomputable def Pm (m : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 m, (-1:ℝ)^(k+1) * (m.choose k) * (3/25:ℝ)^k * s^(k-1)

theorem wallis_prod (n : ℕ) :
    ∏ i ∈ range n, (2 * (i : ℝ) + 1) / (2 * i + 2) = ((2*n).choose n : ℝ) / 4^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih]
    have h := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have h' : ((k:ℝ) + 1) * ((2*(k+1)).choose (k+1) : ℕ) = 2 * (2 * k + 1) * ((2*k).choose k : ℕ) := by
      exact_mod_cast h
    have hk : (0:ℝ) < k + 1 := by positivity
    rw [pow_succ]
    field_simp
    push_cast at h' ⊢
    nlinarith [h']

theorem integral_sin_even (j : ℕ) :
    ∫ x in (0:ℝ)..π, sin x ^ (2 * j) = π * (((2*j).choose j : ℝ) / 4^j) := by
  rw [integral_sin_pow_even, wallis_prod]

theorem wallis_amp (m : ℕ) : 1 / π * ∫ x in (0:ℝ)..π, Pm m (sin x ^ 2) = (ampQ m : ℝ) := by
  unfold Pm
  rw [intervalIntegral.integral_finsetSum (fun k _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  have e (k : ℕ) (hk : k ∈ Icc 1 m) : ∫ x in (0:ℝ)..π, (-1:ℝ)^(k+1) * (m.choose k) * (3/25:ℝ)^k * (sin x ^ 2)^(k-1) =
      π * ((-1:ℝ)^(k+1) * (3/25:ℝ)^k * (m.choose k) * ((2*k-2).choose (k-1)) / 4^(k-1)) := by
    rw [intervalIntegral.integral_const_mul]
    simp_rw [← pow_mul]
    rw [integral_sin_even, show 2 * k - 2 = 2 * (k - 1) by omega]
    ring
  rw [sum_congr rfl e, ← mul_sum, ← mul_assoc, one_div_mul_cancel pi_pos.ne', one_mul, ampQ]
  push_cast
  rfl

/-- **Fact (B′)**, the analytic core of (5), proved in Integrals/Thin.lean: monotonicity of `B(r)` together with the
reduction of `∫₀^∞ ·/t²` to `∫₀^π ·/sin²`, stated against the polynomial `P_m`. -/
def ThinIntegral' : Prop := ∀ (r : ℝ) (m : ℕ), 1 ≤ m → (m:ℝ) ≤ r →
  MeasureTheory.IntegrableOn (fun t => (1 - (1 - 3/25 * Real.sin t ^ 2) ^ r) / t ^ 2) (Set.Ioi 0) ∧
  Real.sqrt (r / m) * (1 / π * ∫ x in (0:ℝ)..π, Pm m (sin x ^ 2)) ≤
    2 / π * ∫ t in Set.Ioi (0:ℝ), (1 - (1 - 3/25 * Real.sin t ^ 2) ^ r) / t ^ 2

theorem thinIntegral_of' (h : ThinIntegral') : ThinIntegral := fun r m h1 h2 => by
  obtain ⟨hi, hb⟩ := h r m h1 h2
  rw [wallis_amp] at hb
  exact ⟨hi, hb⟩

end SG
end FangHuang
