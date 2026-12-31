module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace OneSymbol
open MvPolynomial
variable {σ : Type}

abbrev Poly (σ : Type) := MvPolynomial σ ℚ
abbrev RatFun (σ : Type) := FractionRing (Poly σ)
abbrev embed (σ : Type) := algebraMap (Poly σ) (RatFun σ)

theorem fractions (z : RatFun σ) :
    ∃ a b : Poly σ, embed σ b ≠ 0 ∧ embed σ a = z * embed σ b := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (Poly σ) z
  have hne := (map_ne_zero_iff (embed σ)
    (IsFractionRing.injective (Poly σ) (RatFun σ))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  exact ⟨a,b,hne,(div_eq_iff hne).mp h⟩

/-- The quotient rule, with the denominator chosen separately at each point. -/
def diff (i : σ) (z : RatFun σ) : RatFun σ :=
  let a := (fractions z).choose
  let b := (fractions z).choose_spec.choose
  (embed σ (pderiv i a) - z * embed σ (pderiv i b)) / embed σ b

theorem diff_rep (i : σ) (z : RatFun σ) (a b : Poly σ)
    (_hb : embed σ b ≠ 0) (ha : embed σ a = z * embed σ b) :
    diff i z * embed σ b = embed σ (pderiv i a) - z * embed σ (pderiv i b) := by
  unfold diff
  let c := (fractions z).choose
  let d := (fractions z).choose_spec.choose
  have hd : embed σ d ≠ 0 := (fractions z).choose_spec.choose_spec.1
  have hc : embed σ c = z * embed σ d := (fractions z).choose_spec.choose_spec.2
  have e : c * b = a * d := by
    apply IsFractionRing.injective (Poly σ) (RatFun σ)
    change embed σ _ = embed σ _
    rw [map_mul, map_mul, hc, ha]
    ring
  have he := congrArg (fun x => embed σ (pderiv i x)) e
  simp only [pderiv_mul, map_add, map_mul, hc, ha] at he
  change (embed σ (pderiv i c) - z * embed σ (pderiv i d)) / embed σ d * _ = _
  rw [div_mul_eq_mul_div, div_eq_iff hd]
  linear_combination he

theorem diff_embed (i : σ) (a : Poly σ) :
    diff i (embed σ a) = embed σ (pderiv i a) := by
  simpa using diff_rep i (embed σ a) a 1 (by simp) (by simp)

theorem diff_add (i : σ) (x y : RatFun σ) :
    diff i (x + y) = diff i x + diff i y := by
  obtain ⟨a,b,hb,ha⟩ := fractions x
  obtain ⟨c,d,hd,hc⟩ := fractions y
  have hn : embed σ (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
  apply mul_right_cancel₀ hn
  rw [diff_rep i _ (a*d+c*b) _ hn (by simp only [map_mul, map_add, ha, hc]; ring)]
  simp only [pderiv_mul, map_add, map_mul, ha, hc]
  linear_combination -(embed σ d) * diff_rep i x a b hb ha - (embed σ b) * diff_rep i y c d hd hc

theorem diff_mul (i : σ) (x y : RatFun σ) :
    diff i (x * y) = diff i x * y + x * diff i y := by
  obtain ⟨a,b,hb,ha⟩ := fractions x
  obtain ⟨c,d,hd,hc⟩ := fractions y
  have hn : embed σ (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
  apply mul_right_cancel₀ hn
  rw [diff_rep i _ (a*c) _ hn (by simp only [map_mul, ha, hc]; ring)]
  simp only [pderiv_mul, map_add, map_mul, ha, hc]
  linear_combination -(y * embed σ d) * diff_rep i x a b hb ha -
    (x * embed σ b) * diff_rep i y c d hd hc

@[simp] theorem diff_zero (i : σ) : diff i 0 = 0 := by
  simpa using diff_embed i 0

@[simp] theorem diff_var (i j : σ) [DecidableEq σ] :
    diff i (embed σ (X j)) = if j = i then 1 else 0 := by
  rw [diff_embed]
  by_cases h : j = i
  · simp [h]
  · simp [pderiv_X_of_ne h, h]

theorem diff_sum {α : Type} (i : σ) (s : Finset α) (v : α → RatFun σ) :
    diff i (∑ a ∈ s, v a) = ∑ a ∈ s, diff i (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, diff_add, ih]

/-- Differentiate a vanishing matrix row. Only the entries of M are
differentiated on the left, even when the input depends on i. -/
theorem diff_kernel {α : Type} [Fintype α] (i : σ) (M w : α → RatFun σ)
    (h : ∑ a, M a * w a = 0) :
    ∑ a, diff i (M a) * w a = -∑ a, M a * diff i (w a) := by
  apply eq_neg_of_add_eq_zero_left
  have e := congrArg (diff i) h
  simpa only [diff_sum, diff_mul, Finset.sum_add_distrib, diff_zero] using e

end OneSymbol
