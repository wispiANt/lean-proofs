module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons

@[expose] public section

/-! Signed sums up to a cutoff, and the one-sided quadrature of §30.2. -/

open Finset MeasureTheory
open scoped BigOperators

namespace WindowShort

/-- `Σ_j f(j) (1{j ≤ T} - 1{j ≤ 0})`. -/
noncomputable def signedSum (f : ℤ → ℝ) (T : ℤ) : ℝ := ∑ j ∈ Ioc 0 T, f j - ∑ j ∈ Ioc T 0, f j

theorem signedSum_of_nat (f : ℤ → ℝ) (n : ℕ) :
    signedSum f n = ∑ i ∈ range n, f ((i : ℤ) + 1) := by
  unfold signedSum
  rw [Ioc_eq_empty (by omega : ¬ (n : ℤ) < 0), sum_empty, sub_zero]
  symm
  refine sum_nbij (fun i => (i : ℤ) + 1) (fun i hi => ?_) (fun i _ j _ h => ?_) (fun j hj => ?_)
    fun _ _ => rfl
  · have := mem_range.mp hi
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · have h' : (i : ℤ) + 1 = j + 1 := h
    omega
  · obtain ⟨h₁, h₂⟩ := mem_Ioc.mp (mem_coe.mp hj)
    exact ⟨(j - 1).toNat, mem_coe.mpr (mem_range.mpr (by omega)), by
      change ((j - 1).toNat : ℤ) + 1 = j; omega⟩

theorem signedSum_of_neg (f : ℤ → ℝ) (n : ℕ) :
    signedSum f (-(n : ℤ)) = -∑ i ∈ range n, f (-(i : ℤ)) := by
  unfold signedSum
  rw [Ioc_eq_empty (by omega : ¬ (0 : ℤ) < -(n : ℤ)), sum_empty, zero_sub]
  congr 1
  symm
  refine sum_nbij (fun i => -(i : ℤ)) (fun i hi => ?_) (fun i _ j _ h => ?_) (fun j hj => ?_)
    fun _ _ => rfl
  · have := mem_range.mp hi
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · have h' : -(i : ℤ) = -j := h
    omega
  · obtain ⟨h₁, h₂⟩ := mem_Ioc.mp (mem_coe.mp hj)
    exact ⟨(-j).toNat, mem_coe.mpr (mem_range.mpr (by omega)), by
      change -((-j).toNat : ℤ) = j; omega⟩

theorem signedSum_id (T : ℤ) : signedSum (fun j => (j : ℝ)) T = ((T : ℝ)^2 + T) / 2 := by
  obtain ⟨n, rfl | rfl⟩ := T.eq_nat_or_neg
  · rw [signedSum_of_nat]
    push_cast
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  · rw [signedSum_of_neg]
    push_cast
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, neg_add, ih]; push_cast; ring

theorem signedSum_add (f g : ℤ → ℝ) (T : ℤ) :
    signedSum (fun j => f j + g j) T = signedSum f T + signedSum g T := by
  unfold signedSum; rw [sum_add_distrib, sum_add_distrib]; ring

theorem signedSum_mul (k : ℝ) (f : ℤ → ℝ) (T : ℤ) :
    signedSum (fun j => k * f j) T = k * signedSum f T := by
  unfold signedSum; rw [← mul_sum, ← mul_sum]; ring

/-- A signed sum is at most the number of its terms times their bound. -/
theorem signedSum_le {f : ℤ → ℝ} {T : ℤ} {B : ℝ}
    (h : ∀ j : ℤ, |(j : ℝ)| ≤ |(T : ℝ)| → |f j| ≤ B) : signedSum f T ≤ |(T : ℝ)| * B := by
  obtain ⟨n, rfl | rfl⟩ := T.eq_nat_or_neg
  · rw [signedSum_of_nat]
    calc
      _ ≤ ∑ _i ∈ range n, B := by
        refine sum_le_sum fun i hi => (le_abs_self _).trans (h _ ?_)
        have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hi
        push_cast
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact hi'
      _ = _ := by simp
  · rw [signedSum_of_neg, ← sum_neg_distrib]
    calc
      _ ≤ ∑ _i ∈ range n, B := by
        refine sum_le_sum fun i hi => (neg_le_abs _).trans (h _ ?_)
        have hi' : (i : ℝ) ≤ n := by exact_mod_cast (mem_range.mp hi).le
        push_cast
        rw [abs_neg, abs_neg, Nat.abs_cast, Nat.abs_cast]
        exact hi'
      _ = _ := by simp

/-- `ψ(t) = ∫₀ᵗ φ`, `φ(x) = exp (-c x² / 2)`. -/
noncomputable def psi (c t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, Real.exp (-(c * x^2 / (1 + 1)))

theorem integral_scaled {c P : ℝ} (hP : 0 < P) (t : ℝ) :
    (∫ x in (0 : ℝ)..t, Real.exp (-(c * x^2 / (2 * P^2)))) = P * psi c (t / P) := by
  unfold psi
  have h := intervalIntegral.integral_comp_div (a := 0) (b := t)
    (fun x => Real.exp (-(c * x^2 / (1 + 1)))) hP.ne'
  rw [zero_div, smul_eq_mul] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  congr 2
  field_simp
  ring

theorem psi_neg (c t : ℝ) : psi c (-t) = -psi c t := by
  unfold psi
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t)
    (fun x => Real.exp (-(c * x^2 / (1 + 1))))
  simp only [neg_sq, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

/-- The signed Gaussian sum is at most the integral, on both sides of the centre. -/
theorem signedSum_gaussian_le {c P : ℝ} (hc : 0 ≤ c) (hP : 0 < P) (T : ℤ) :
    signedSum (fun j => Real.exp (-(c * (j : ℝ)^2 / (2 * P^2)))) T ≤ P * psi c (T / P) := by
  have hanti (n : ℕ) : AntitoneOn (fun x : ℝ => Real.exp (-(c * x^2 / (2 * P^2))))
      (Set.Icc 0 (0 + (n : ℝ))) := by
    intro x hx y _ hxy
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have := pow_le_pow_left₀ hx.1 hxy 2
    gcongr
  obtain ⟨n, rfl | rfl⟩ := T.eq_nat_or_neg
  · rw [signedSum_of_nat]
    have h := (hanti n).sum_le_integral
    rw [zero_add, integral_scaled hP] at h
    push_cast
    simpa using h
  · rw [signedSum_of_neg]
    have h := (hanti n).integral_le_sum
    rw [zero_add, integral_scaled hP] at h
    push_cast
    rw [neg_div, psi_neg, mul_neg]
    refine neg_le_neg ?_
    simpa using h

end WindowShort
