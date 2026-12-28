module

public import Joined.LastTools.SliceNormal
public import Joined.PermutationConcentration
public import Joined.PermutationRows
public import Joined.Window.Statements

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace WindowCompare

private theorem uniform_permutation_normal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : ι → ℝ) (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (hn : 1 < Fintype.card ι)
    {A B s s₀ : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hs₀ : 0 < s₀) (hss : s₀ ≤ s)
    (hab : ∀ i, |a i| ≤ A) (hbb : ∀ i, |b i| ≤ B)
    (hS : (𝔼 π : Equiv.Perm ι, permutationScore a b π ^ 2) = s ^ 2) (x : ℝ) :
    |(𝔼 π : Equiv.Perm ι, if permutationScore a b π ≤ x then (1 : ℝ) else 0) -
      LastTools.Phi (x / s)| ≤ (32 * A / s₀) * B := by
  classical
  have hs : 0 < s := hs₀.trans_le hss
  let t := A * B / s₀
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht : (32 * A / s₀) * B = 32 * t := by dsimp [t]; ring
  rw [ht]
  by_cases hlarge : 1 ≤ 32 * t
  · refine le_trans ?_ hlarge
    have hl : 0 ≤ 𝔼 π : Equiv.Perm ι, if permutationScore a b π ≤ x then (1 : ℝ) else 0 :=
      expect_nonneg fun _ _ => by split_ifs <;> norm_num
    have hu : (𝔼 π : Equiv.Perm ι, if permutationScore a b π ≤ x then (1 : ℝ) else 0) ≤ 1 :=
      (expect_le_expect (g := fun _ => 1) (fun _ _ => by split_ifs <;> norm_num)).trans_eq
        (Fintype.expect_const _)
    exact abs_le.mpr ⟨by linarith [LastTools.Phi_lt_one (x / s)],
      by linarith [LastTools.Phi_nonneg (x / s)]⟩
  let P := permutation_exchange_pair a b ha hb s hs
  have hnorm : (∑ T : PermutationStep ι, permutationStepWeight ι *
      (permutationScore a b T.1 / s) ^ 2) = 1 := by
    rw [permutation_step_expectation (fun π => (permutationScore a b π / s) ^ 2)]
    rw [show (fun π => (permutationScore a b π / s) ^ 2) =
      (fun π => (s ^ 2)⁻¹ * permutationScore a b π ^ 2) by
        funext π; rw [div_pow, div_eq_inv_mul]]
    rw [← mul_expect, hS, inv_mul_cancel₀ (by positivity)]
  have hstep : ∀ T : PermutationStep ι, T ∈ univ →
      |permutationScore a b T.1 / s - permutationScore a b (transposePositions T) / s| ≤ 4 * t := by
    intro T _
    rw [← sub_div, permutation_score_step, abs_div, abs_mul, abs_of_pos hs]
    have h₁ : |a T.2.1 - a T.2.2| ≤ 2 * A :=
      (abs_sub _ _).trans (by linarith [hab T.2.1, hab T.2.2])
    have h₂ : |b (T.1 T.2.1) - b (T.1 T.2.2)| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hbb (T.1 T.2.1), hbb (T.1 T.2.2)])
    calc
      _ ≤ (2 * A * (2 * B)) / s := div_le_div_of_nonneg_right
        (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)) hs.le
      _ ≤ (2 * A * (2 * B)) / s₀ := div_le_div_of_nonneg_left (by positivity) hs₀ hss
      _ = _ := by dsimp [t]; ring
  have hvar : (∑ T : PermutationStep ι, permutationStepWeight ι *
      (permutationVariation a b T.1 / s ^ 2 - 1) ^ 2) ≤ (2 * t) ^ 2 := by
    rw [permutation_step_expectation (fun π => (permutationVariation a b π / s ^ 2 - 1) ^ 2)]
    rw [show (fun π => (permutationVariation a b π / s ^ 2 - 1) ^ 2) =
      (fun π => (s ^ 4)⁻¹ * (permutationVariation a b π - s ^ 2) ^ 2) by
        funext π; field_simp]
    rw [← mul_expect]
    calc
      _ ≤ (s ^ 4)⁻¹ * (4 * (A * B) ^ 2 * s ^ 2) := mul_le_mul_of_nonneg_left
        (permutation_variation_bound a b ha hb hn hA.le hab hbb hS) (by positivity)
      _ = (2 * (A * B / s)) ^ 2 := by field_simp; ring
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hs₀ hss)
          (by norm_num)
  have hh := P.kolmogorov hnorm hstep (show 0 ≤ 2 * t by positivity) hvar (x / s)
  have he (π : Equiv.Perm ι) : permutationScore a b π / s ≤ x / s ↔
      permutationScore a b π ≤ x := div_le_div_iff_of_pos_right hs
  rw [permutation_step_expectation (fun π => if permutationScore a b π / s ≤ x / s then (1 : ℝ) else 0)] at hh
  simpa only [he] using hh.trans (show 3 * (2 * t) + 3.13 * (4 * t) +
    (4 * t) * (2 * t) / 2 ≤ 32 * t by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr
      (show t ≤ 1 by linarith))])

private theorem density_as_expectation {Ω : Type*} (S : Finset Ω) (E : Ω → Prop)
    [DecidablePred E] :
    Window.density S E = 𝔼 X ∈ S, if E X then (1 : ℝ) else 0 := by
  rw [Window.density, expect_eq_sum_div_card, sum_boole]

private theorem coefficient_center_bound {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ)
    {A : ℝ} (hA : ∀ i, |a i| ≤ A) (i : ι) :
    |a i - 𝔼 j, a j| ≤ 2 * A := by
  have hl : -A ≤ 𝔼 j, a j := by
    rw [← Fintype.expect_const (ι := ι) (-A)]
    exact expect_le_expect fun j _ => (abs_le.mp (hA j)).1
  have hu : (𝔼 j, a j) ≤ A := by
    rw [← Fintype.expect_const (ι := ι) A]
    exact expect_le_expect fun j _ => (abs_le.mp (hA j)).2
  have hm : |𝔼 j, a j| ≤ A := abs_le.mpr ⟨hl, hu⟩
  exact (abs_sub _ _).trans (by linarith [hA i])


theorem disjoint_normal : Window.Stmt_2_13b := by
  classical
  intro q A s₀ hA hs₀
  refine ⟨32 * (2 * A) / s₀, by positivity, ?_⟩
  intro n d hqd b a hb hnorm ha
  dsimp only
  let S := Window.disjointRows n d q
  let V (X : Fin q → Window.Row n) := ∑ i, a i * Window.score b (X i)
  let s := Real.sqrt (Window.expectation S fun X => (V X)^2)
  change s₀ ≤ s → ∀ x : ℝ, |Window.density S (fun X => V X ≤ x) -
    Window.normalCDF (x / s)| ≤ (32 * (2 * A) / s₀) * Window.maxAbs b
  intro hss x
  have hq : 0 < q := by
    by_contra! hq
    have h : q = 0 := by omega
    subst q
    simp [s, V, Window.expectation] at hss
    linarith
  have hd : 0 < d := by
    by_contra! hd
    have h : d = 0 := by omega
    simp [h] at hnorm
  have hn₁ : 1 < n := by
    have hdn : d ≤ n := (Nat.le_mul_of_pos_left _ hq).trans hqd
    by_contra! h
    have h' : n = 1 := by omega
    simp [h'] at hnorm
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let P := positionRows hqd
  have hP : P ∈ S := position_rows_mem _
  let c := rowCoefficients P a
  let c₀ (i : Fin n) := c i - 𝔼 j, c j
  have hcent : ∑ i, b i = 0 := hb
  have he (π : Equiv.Perm (Fin n)) : permutationScore c₀ b π = V (π • P) := by
    have h := permutation_centered_score c b π
    have hbmean : (𝔼 j, b j) = 0 := by simp [Fintype.expect_eq_sum_div_card, hcent]
    simp only [hbmean, sub_zero, hcent, mul_zero] at h
    exact h.trans (permutation_score_rows P a b π)
  have hnonneg : 0 ≤ Window.expectation S (fun X => V X ^ 2) := by
    unfold Window.expectation
    positivity
  have hS : (𝔼 π : Equiv.Perm (Fin n), permutationScore c₀ b π ^ 2) = s ^ 2 := by
    simp only [he, disjoint_row_orbit hP (fun X => V X ^ 2)]
    rw [Real.sq_sqrt hnonneg, expect_eq_sum_div_card, Window.expectation]
  have hm (i : Fin n) : |b i| ≤ Window.maxAbs b := by
    unfold Window.maxAbs
    have h : Real.toNNReal |b i| ≤ univ.sup (fun j => Real.toNNReal |b j|) :=
      le_sup (f := fun j => Real.toNNReal |b j|) (mem_univ i)
    simpa only [Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr h
  have ht := uniform_permutation_normal c₀ b (centered_coefficient_sum c) hcent
    (by simpa using hn₁) (show 0 < 2 * A by positivity) (by unfold Window.maxAbs; positivity)
    hs₀ hss (coefficient_center_bound c (row_coefficients_bound hP a hA.le ha)) hm hS x
  rw [density_as_expectation, ← disjoint_row_orbit hP (fun X => if V X ≤ x then (1 : ℝ) else 0)]
  simpa only [he, LastTools.Phi_eq_gaussian, MeasureTheory.Measure.real_def, Window.normalCDF] using ht

end WindowCompare
