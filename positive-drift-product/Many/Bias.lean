module

-- Trimmed copy for the unequal-bias theorem: measure conversion, with cancel_free from Many.Measure.
-- Adapted from erdos-frankl-cross EF.Bias (Apache-2.0). Local imports and reduced scope.
public import Many.Weight
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section


open Finset
namespace EF
variable {n r t l : ℕ} {p : ℝ}

theorem measure_dual (hp : 0 < p) (F : Family n) :
    μ p F = p^n * weight (odds p) (dual F) := by
  unfold μ weight dual
  rw [sum_image (fun X _ Y _ he => by
    simpa using congrArg (fun Z : PointSet n => Zᶜ) he), mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [card_compl, Fintype.card_fin, odds, div_pow]
  conv_rhs =>
    lhs
    rw [← Nat.add_sub_of_le (card_finset_fin_le X), pow_add]
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]

theorem cancel_free (hp : 0 < p) {k : ℕ} (hk : k ≤ n) :
    p^n * (1+odds p)^k = p^(n-k) := by
  have h : p * (1+odds p) = 1 := by
    unfold odds
    field_simp
    linarith
  calc
    _ = p^(n-k) * (p * (1+odds p))^k := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    _ = _ := by rw [h,one_pow,mul_one]

end EF
