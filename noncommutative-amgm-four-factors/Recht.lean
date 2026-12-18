module

public import Zhang.Numerals
public import Recht.Norm

@[expose] public section

open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Recht
noncomputable section
variable {n : ℕ} {m K : Type*} [Fintype m] [DecidableEq m] [RCLike K]
variable {A : Fin n → Mat m K}

open scoped AMGMNumerals in
def count (n : ℕ) : ℝ := (n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ)*(n-3 : ℝ)
def withoutReplacement (A : Fin n → Mat m K) := (count n)⁻¹ • F₄ A
def withReplacement (A : Fin n → Mat m K) := ((1/(n:ℝ)) • S A)^4

lemma withReplacement_sum (A : Fin n → Mat m K) : withReplacement A =
    ((n:ℝ)^4)⁻¹ • ∑ i, ∑ j, ∑ k, ∑ l, A i * A j * A k * A l := by
  simp only [withReplacement,S,pow_succ,pow_zero,one_mul,smul_mul_assoc,mul_smul_comm,
    ← sum_mul,← mul_sum,one_div,smul_smul]
  module

/-- Four-factor Recht–Ré for real or complex PSD matrices, with equality. -/
theorem recht_re (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    ‖withoutReplacement A‖ ≤ ‖withReplacement A‖ ∧
      (‖withoutReplacement A‖ = ‖withReplacement A‖ ↔ Extremal A) := by
  have h0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : count n * (1/(n:ℝ))^4 = rate n := by
    unfold count rate
    field_simp
  have hc : 0 < count n :=
    pos_of_mul_pos_left (e.symm ▸ rate_pos hn) (by positivity : (0:ℝ) ≤ (1/(n:ℝ))^4)
  have h : IsSelfAdjoint ((1/(n:ℝ)) • S A) := by
    change (_ : Mat m K)ᴴ = _
    simp [sHerm ha]
  have a : ‖withReplacement A‖ = (1/(n:ℝ))^4 * ‖S A‖^4 := by
    unfold withReplacement
    rw [show 4 = 2^(2:ℕ) by rfl,h.norm_pow_two_pow,norm_real,
      Real.norm_of_nonneg (by positivity),mul_pow]
  unfold withoutReplacement
  rw [a,norm_real,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hc,
    ← div_eq_inv_mul,div_eq_iff hc.ne',mul_comm _ (count n),← mul_assoc,e]
  exact norm_and_equality hn ha
