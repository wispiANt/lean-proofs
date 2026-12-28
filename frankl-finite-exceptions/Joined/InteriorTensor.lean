module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

open Classical in
noncomputable def interiorDensityAbove {Y : Type*} (T : Finset Y) (d : Y → ℝ) (t : ℝ) : ℝ :=
  𝔼 y ∈ T, if t < d y then 1 else 0

private theorem densityAbove_le_sqrt {Y : Type*} (T : Finset Y) (d : Y → ℝ)
    (hd : ∀ y ∈ T, 0 ≤ d y) :
    let δ := 𝔼 y ∈ T, d y
    interiorDensityAbove T d (Real.sqrt δ) ≤ Real.sqrt δ := by
  classical
  let δ := 𝔼 y ∈ T, d y
  have hδ : 0 ≤ δ := expect_nonneg hd
  change interiorDensityAbove T d (Real.sqrt δ) ≤ Real.sqrt δ
  by_cases hzero : δ = 0
  · have ha := (expect_eq_zero_iff_of_nonneg hd).mp hzero
    rw [hzero,Real.sqrt_zero]
    exact (expect_le_expect (g := fun _ => 0) (fun y hy => by simp [ha y hy])).trans_eq
      (expect_const_zero _)
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 (lt_of_le_of_ne hδ (Ne.symm hzero))
  have hm : Real.sqrt δ * interiorDensityAbove T d (Real.sqrt δ) ≤ δ := by
    rw [interiorDensityAbove, mul_expect]
    apply expect_le_expect
    intro y hy
    by_cases hy' : Real.sqrt δ < d y
    · simpa [hy'] using hy'.le
    · simpa [hy'] using hd y hy
  apply le_of_mul_le_mul_left _ hs
  rw [← sq,Real.sq_sqrt hδ]
  exact hm

open Classical in
/-- The section-density split in §2.10(2). The first estimate applies when a
tail point can be moved to a section of low density. The second controls
the tail points all of whose reachable sections have high density. -/
theorem interior_tensor_section_step {X Y : Type*} (S : Finset X) (T : Finset Y)
    (d : Y → ℝ) (hd : ∀ y ∈ T, 0 ≤ d y) (R : Y → Y → Prop) (g h : X → Y → ℝ)
    (hh : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ h x y)
    (hgh : ∀ x ∈ S, ∀ y ∈ T, g x y ≤ h x y)
    {C₁ C₂ c₁ c₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hhead : ∀ y ∈ T, ∀ y' ∈ T, R y y' →
      (𝔼 x ∈ S, g x y) ≤ C₁ * (d y')^c₁ * 𝔼 x ∈ S, h x y)
    (htail : let δ := 𝔼 y ∈ T, d y
      let B (y : Y) := ∀ y' ∈ T, R y y' → Real.sqrt δ < d y'
      ∀ x ∈ S, (𝔼 y ∈ T, if B y then h x y else 0) ≤
        C₂ * (interiorDensityAbove T d (Real.sqrt δ))^c₂ * 𝔼 y ∈ T, h x y) :
    let δ := 𝔼 y ∈ T, d y
    (𝔼 y ∈ T, 𝔼 x ∈ S, g x y) ≤
      (C₁ * δ^(c₁/2) + C₂ * δ^(c₂/2)) * 𝔼 y ∈ T, 𝔼 x ∈ S, h x y := by
  classical
  let δ := 𝔼 y ∈ T, d y
  let B (y : Y) := ∀ y' ∈ T, R y y' → Real.sqrt δ < d y'
  let r₁ := C₁ * δ^(c₁/2)
  let r₂ := C₂ * δ^(c₂/2)
  have hδ : 0 ≤ δ := expect_nonneg hd
  have hpow (c : ℝ) : (Real.sqrt δ)^c = δ^(c/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ]
    congr 1
    ring
  have hsmall (y : Y) (hy : y ∈ T) (hB : ¬ B y) :
      (𝔼 x ∈ S, g x y) ≤ r₁ * 𝔼 x ∈ S, h x y := by
    have hB' : ∃ y' ∈ T, R y y' ∧ d y' ≤ Real.sqrt δ := by
      by_contra! hn
      exact hB (fun y' hy' hr => hn y' hy' hr)
    obtain ⟨y',hy',hr,hd'⟩ := hB'
    refine (hhead y hy y' hy' hr).trans ?_
    unfold r₁
    rw [← hpow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hd y' hy') hd' hc₁) hC₁)
      (expect_nonneg fun x hx => hh x hx y hy)
  let H (x : X) (y : Y) := if B y then h x y else 0
  have hlarge (x : X) (hx : x ∈ S) : (𝔼 y ∈ T, H x y) ≤ r₂ * 𝔼 y ∈ T, h x y := by
    refine (htail x hx).trans ?_
    unfold r₂
    rw [← hpow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (expect_nonneg fun y _ => by split_ifs <;> norm_num)
        (densityAbove_le_sqrt T d hd) hc₂) hC₂)
      (expect_nonneg fun y hy => hh x hx y hy)
  change _ ≤ (r₁+r₂) * _
  calc
    _ ≤ T.expect (fun y => S.expect (fun x => H x y) + r₁ * S.expect (fun x => h x y)) := by
      refine expect_le_expect fun y hy => ?_
      by_cases hb : B y
      · simp only [H,ite_eq_left hb]
        exact (expect_le_expect fun x hx => hgh x hx y hy).trans
          (le_add_of_nonneg_right (mul_nonneg
            (mul_nonneg hC₁ (Real.rpow_nonneg hδ _)) (expect_nonneg fun x hx => hh x hx y hy)))
      · simp only [H,ite_eq_right hb,expect_const_zero,zero_add]
        exact hsmall y hy hb
    _ = S.expect (fun x => T.expect (H x)) + r₁ * T.expect (fun y => S.expect (fun x => h x y)) := by
      rw [expect_add_distrib]
      congr 1
      · exact expect_comm T S (fun y x => H x y)
      · exact (mul_expect _ _ _).symm
    _ ≤ _ := by
      have hb : S.expect (fun x => T.expect (H x)) ≤
          r₂ * T.expect (fun y => S.expect (fun x => h x y)) := by
        rw [expect_comm T S (fun y x => h x y), mul_expect]
        exact expect_le_expect fun x hx => hlarge x hx
      rw [add_mul, add_comm (r₁ * _)]
      exact add_le_add hb le_rfl

/-- A covariance bound in each block bounds the norm of a two-block
tensor-linear array by the product of the covariance constants. -/
theorem tensor_feature_energy {X Y I J : Type*} [Fintype X] [Fintype Y]
    [Fintype I] [Fintype J] (μ : X → ℝ) (ν : Y → ℝ)
    (φ : X → I → ℝ) (ψ : Y → J → ℝ) {C₁ C₂ : ℝ}
    (hν : ∀ y, 0 ≤ ν y) (hC₁ : 0 ≤ C₁)
    (hφ : ∀ v : I → ℝ, (∑ x, μ x * (∑ i, v i * φ x i)^2) ≤ C₁ * ∑ i, (v i)^2)
    (hψ : ∀ v : J → ℝ, (∑ y, ν y * (∑ j, v j * ψ y j)^2) ≤ C₂ * ∑ j, (v j)^2)
    (a : I → J → ℝ) :
    (∑ y, ν y * ∑ x, μ x * (∑ i, (∑ j, a i j * ψ y j) * φ x i)^2) ≤
      C₁ * C₂ * ∑ i, ∑ j, (a i j)^2 := by
  calc
    _ ≤ ∑ y, ν y * (C₁ * ∑ i, (∑ j, a i j * ψ y j)^2) := by
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hφ _) (hν y)
    _ = C₁ * ∑ i, ∑ y, ν y * (∑ j, a i j * ψ y j)^2 := by
      calc
        _ = C₁ * ∑ y, ν y * ∑ i, (∑ j, a i j * ψ y j)^2 := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
        _ = _ := by
          congr 1
          simp_rw [mul_sum]
          exact sum_comm
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC₁
      rw [mul_sum]
      exact sum_le_sum fun i _ => hψ (a i)

end WindowSlices
