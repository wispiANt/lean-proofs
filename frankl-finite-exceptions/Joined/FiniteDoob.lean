module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory
open scoped Interval

namespace WindowRanks

private theorem interval_integral_finite_sum {Ω : Type*} (S : Finset Ω)
    (f : Ω → ℝ → ℝ) (B : ℝ) (h : ∀ x ∈ S, IntervalIntegrable (f x) volume 0 B) :
    (∫ t in 0..B, (∑ x ∈ S, f x) t) = ∑ x ∈ S, ∫ t in 0..B, f x t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx]
    simp only [Pi.add_apply]
    have hTail (y : Ω) (hy : y ∈ S) := h y (mem_insert_of_mem hy)
    rw [intervalIntegral.integral_add (h x (mem_insert_self _ _))
      (IntervalIntegrable.sum S hTail),ih hTail]

open Classical in
/-- The finite first-crossing inequality gives Doob's squared maximal
inequality. Integrating the crossing bound sums its contribution at
each possible height of the running maximum. -/
theorem finite_doob_l2_of_crossing {Ω : Type*} [Fintype Ω]
    (w X Y : Ω → ℝ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ x, 0 ≤ w x)
    (hX : ∀ x, X x ∈ Set.Icc 0 B) (hY : ∀ x, 0 ≤ Y x)
    (hCross : ∀ t ∈ Set.Icc 0 B,
       t*(∑ x, if t ≤ X x then w x else 0) ≤
         ∑ x, if t ≤ X x then w x*Y x else 0) :
    (∑ x, w x*(X x)^2) ≤ 4*(∑ x, w x*(Y x)^2) := by
  classical
  let L (x : Ω) (t : ℝ) := Set.indicator (Set.Iic (X x)) (fun t => w x*t) t
  let R (x : Ω) (t : ℝ) := Set.indicator (Set.Iic (X x)) (fun _ => w x*Y x) t
  have hLint (x : Ω) : IntervalIntegrable (L x) volume 0 B := by
    have h : Continuous (fun t : ℝ => w x*t) := by fun_prop
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (h.intervalIntegrable 0 B)).indicator measurableSet_Iic
  have hRint (x : Ω) : IntervalIntegrable (R x) volume 0 B := by
    have h : Continuous (fun _ : ℝ => w x*Y x) := by fun_prop
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (h.intervalIntegrable 0 B)).indicator measurableSet_Iic
  have hp (t : ℝ) (ht : t ∈ Set.Icc 0 B) : (∑ x, L x t) ≤ ∑ x, R x t := by
    have hh := hCross t ht
    rw [mul_sum] at hh
    convert hh using 1
    · apply sum_congr rfl
      intro x _
      by_cases h : t ≤ X x <;> simp [L,h,mul_comm]
    · apply sum_congr rfl
      intro x _
      by_cases h : t ≤ X x <;> simp [R,h]
  have hInt := intervalIntegral.integral_mono_on hB
    (IntervalIntegrable.sum univ (fun x _ => hLint x))
    (IntervalIntegrable.sum univ (fun x _ => hRint x)) (fun t ht => by
      rw [Finset.sum_apply t univ L,Finset.sum_apply t univ R]
      exact hp t ht)
  have hL (x : Ω) : (∫ t in 0..B, L x t) = w x*(X x)^2/2 := by
    have hh : Set.Iic (X x) = {t : ℝ | t ≤ X x} := rfl
    unfold L
    rw [hh,intervalIntegral.integral_indicator (hX x),intervalIntegral.integral_const_mul,
      integral_id]
    ring
  have hR (x : Ω) : (∫ t in 0..B, R x t) = w x*X x*Y x := by
    have hh : Set.Iic (X x) = {t : ℝ | t ≤ X x} := rfl
    unfold R
    rw [hh,intervalIntegral.integral_indicator (hX x),intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    ring
  rw [interval_integral_finite_sum univ L B (fun x _ => hLint x),
    interval_integral_finite_sum univ R B (fun x _ => hRint x)] at hInt
  simp only [hL,hR,← sum_div] at hInt
  let A := ∑ x, w x*(X x)^2
  let D := ∑ x, w x*(Y x)^2
  let C := ∑ x, w x*X x*Y x
  have hC : 0 ≤ C := sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hw x) (hX x).1) (hY x)
  have hA : 0 ≤ A := sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  let u x := Real.sqrt (w x)*X x
  let v x := Real.sqrt (w x)*Y x
  have hCS := sum_mul_sq_le_sq_mul_sq univ u v
  have hUV (x : Ω) : u x*v x = w x*X x*Y x := by
    dsimp only [u,v]
    calc
      _ = (Real.sqrt (w x))^2*X x*Y x := by ring
      _ = _ := by rw [Real.sq_sqrt (hw x)]
  simp only [hUV,u,v,mul_pow,Real.sq_sqrt (hw _)] at hCS
  change C^2 ≤ A*D at hCS
  change A/2 ≤ C at hInt
  change A ≤ 4*D
  by_cases hz : A = 0
  · rw [hz]
    exact mul_nonneg (by norm_num) (sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _))
  · have hPos : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
    have hSq := (sq_le_sq₀ (by positivity : 0 ≤ A/2) hC).mpr hInt
    apply le_of_mul_le_mul_right _ hPos
    nlinarith only [hSq,hCS]

end WindowRanks
