module

public import Joined.TrialLossScale

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_components_L2 {Ω : Type*} (A : Finset Ω) (ha : A.Nonempty)
    (a b x y u v : Ω → ℝ) (K J H G e δ : ℝ) (hK : 0 ≤ K)
    (ha₂ : (𝔼 i ∈ A, a i ^ 2) ≤ G*e^2) (hb₂ : (𝔼 i ∈ A, b i ^ 2) ≤ G*e^2)
    (hx : (𝔼 i ∈ A, x i ^ 2) ≤ 24*e^2) (hy : (𝔼 i ∈ A, y i ^ 2) ≤ 24*e^2)
    (hu : (𝔼 i ∈ A, u i ^ 2) ≤ H*e^2) (hv : (𝔼 i ∈ A, v i ^ 2) ≤ H*e^2)
    (hδ : |δ| ≤ e) :
    (𝔼 i ∈ A, (K*(J*(a i+b i)+|x i+y i|+|u i+v i+δ|/2))^2) ≤
      K^2*(16*J^2*G+384+4*H+1)*e^2 := by
  have pair (s t : ℝ) : (s+t)^2 ≤ 2*(s^2+t^2) := by nlinarith [sq_nonneg (s-t)]
  have step (i : Ω) :
      (K*(J*(a i+b i)+|x i+y i|+|u i+v i+δ|/2))^2 ≤
      K^2*(8*J^2*(a i^2+b i^2) + 8*(x i^2+y i^2) + 2*(u i^2+v i^2) + e^2) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have ht := pair (J*(a i+b i)) |x i+y i|
    have hs := pair (J*(a i+b i)+|x i+y i|) (|u i+v i+δ|/2)
    rw [mul_pow,sq_abs] at ht
    rw [div_pow,sq_abs] at hs
    have hd := pow_le_pow_left₀ (abs_nonneg _) hδ 2
    rw [sq_abs] at hd
    linarith only [hs,ht,mul_le_mul_of_nonneg_left (pair (a i) (b i)) (sq_nonneg J),
      pair (x i) (y i),pair (u i+v i) δ,pair (u i) (v i),hd]
  refine (expect_le_expect fun i _ => step i).trans ?_
  simp only [← mul_expect,expect_add_distrib,expect_const ha]
  rw [mul_assoc (K^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add ha₂ hb₂) (sq_nonneg J),hx,hy,hu,hv]

end Window.Pairs
