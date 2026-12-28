module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

private theorem expect_mul_centered_zero {Ω Λ : Type*} [Fintype Λ] (S : Finset Ω)
    (hS : S.Nonempty) (w : Λ → ℝ) (hw : ∑ u, w u = 1) (F : Ω → Λ → ℝ) :
    let μ := 𝔼 o ∈ S, ∑ u, w u*F o u
    (𝔼 o ∈ S, ∑ u, w u*(F o u-μ)) = 0 := by
  intro μ
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hw,one_mul,expect_sub_distrib,expect_const hS]
  exact sub_self μ

/-- The squared error of a sum of two cutoff experiments is the sum
of their private conditional variances and the squared error of their
conditional means. Each experiment first chooses an order and then a
private value. -/
theorem conditional_pair_variance_identity {Ω Ω' Λ Λ' : Type*} [Fintype Λ] [Fintype Λ']
    (S : Finset Ω) (T : Finset Ω') (hS : S.Nonempty) (hT : T.Nonempty)
    (w : Λ → ℝ) (v : Λ' → ℝ) (hw : ∑ u, w u = 1) (hv : ∑ u, v u = 1)
    (F : Ω → Λ → ℝ) (G : Ω' → Λ' → ℝ) (c : ℝ) :
    let μ := 𝔼 o ∈ S, ∑ u, w u*F o u
    let ν := 𝔼 p ∈ T, ∑ u, v u*G p u
    (𝔼 o ∈ S, 𝔼 p ∈ T, ∑ u, ∑ z, w u*v z*(F o u+G p z-c)^2) =
      (𝔼 o ∈ S, ∑ u, w u*(F o u-μ)^2) +
      (𝔼 p ∈ T, ∑ z, v z*(G p z-ν)^2) + (μ+ν-c)^2 := by
  intro μ ν
  let X (o : Ω) (u : Λ) := F o u-μ
  let Y (p : Ω') (z : Λ') := G p z-ν
  let d := μ+ν-c
  have hSq (o : Ω) (p : Ω') (u : Λ) (z : Λ') :
      w u*v z*(F o u+G p z-c)^2 =
      w u*v z*(X o u)^2+w u*v z*(Y p z)^2+w u*v z*d^2 +
      (2*d)*(w u*v z*X o u)+(2*d)*(w u*v z*Y p z)+2*(w u*v z*X o u*Y p z) := by
    dsimp [X,Y,d]
    ring
  have hμ : (𝔼 o ∈ S, ∑ u, w u*X o u) = 0 := expect_mul_centered_zero S hS w hw F
  have hν : (𝔼 p ∈ T, ∑ z, v z*Y p z) = 0 := expect_mul_centered_zero T hT v hv G
  have hSum (o : Ω) (p : Ω') :
      (∑ u, ∑ z, w u*v z*(F o u+G p z-c)^2) =
      (∑ u, w u*(X o u)^2)+(∑ z, v z*(Y p z)^2)+d^2+
        (2*d)*(∑ u, w u*X o u)+(2*d)*(∑ z, v z*Y p z)+
        2*((∑ u, w u*X o u)*(∑ z, v z*Y p z)) := by
    simp only [hSq,sum_add_distrib,← mul_sum]
    have hZ (a : ℝ) (u : Λ) : (∑ z, w u*v z*a) = w u*a := by
      calc
        _ = ∑ z, (w u*a)*v z := sum_congr rfl (fun _ _ => by ring)
        _ = _ := by rw [← mul_sum,hv,mul_one]
    have hY (a : Λ' → ℝ) (u : Λ) :
        (∑ z, w u*v z*a z) = w u*(∑ z, v z*a z) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    have hCross (u : Λ) : (∑ z, w u*v z*X o u*Y p z) =
        (w u*X o u)*(∑ z, v z*Y p z) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    simp only [hZ,hCross,hY,← sum_mul,hw,one_mul]
  simp only [hSum,expect_add_distrib,← mul_expect,expect_const hT,hν,mul_zero,add_zero,
    expect_const hS,hμ]
  rfl

end WindowRanks
