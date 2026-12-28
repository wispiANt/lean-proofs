module

public import Joined.Location.CentralRankMoments

@[expose] public section

namespace Window.Location

open Finset

/-- The omitted rank terms in the trimmed covariance decay with
the square root of the Bernstein tail mass. -/
theorem end_tail_moments {Ω : Type*} [DecidableEq Ω]
    (S T : Finset Ω) (p z : Ω → ℝ) (s D : ℝ)
    (hp : ∀ k ∈ S, 0 ≤ p k) (hMass : ∑ k ∈ S,p k = 1)
    (hD : 0 ≤ D) (hD₁ : D ≤ 1)
    (hTail : (∑ k ∈ S \ T,p k) ≤ D)
    (hV : ∑ k ∈ S,p k*(z k)^2 ≤ s) :
    (∑ k ∈ S \ T,p k*|z k|)+(∑ k ∈ S \ T,p k)*(∑ k ∈ S,p k*|z k|) ≤
      2*√(D*s) := by
  have hVar₀ : 0 ≤ ∑ k ∈ S,p k*(z k)^2 :=
    sum_nonneg fun k hk => mul_nonneg (hp k hk) (sq_nonneg _)
  have hs : 0 ≤ s := hVar₀.trans hV
  let F (A : Finset Ω) := ∑ k ∈ A,p k*|z k|
  have hCS (A : Finset Ω) (hA : A ⊆ S) :
      F A ≤ √((∑ k ∈ A,p k)*s) := by
    have h := sum_mul_sq_le_sq_mul_sq A (fun k => √(p k)) (fun k => √(p k)*|z k|)
    have hS₁ (k : Ω) (hk : k ∈ A) : (√(p k))^2 = p k := Real.sq_sqrt (hp k (hA hk))
    have hS₂ (k : Ω) (hk : k ∈ A) : (√(p k)*|z k|)^2 = p k*(z k)^2 := by
      rw [mul_pow,hS₁ k hk,sq_abs]
    have hS₃ (k : Ω) (hk : k ∈ A) : √(p k)*(√(p k)*|z k|) = p k*|z k| := by
      rw [← mul_assoc,← sq,hS₁ k hk]
    rw [sum_congr rfl hS₁,sum_congr rfl hS₂,sum_congr rfl hS₃] at h
    have hA₀ : 0 ≤ ∑ k ∈ A,p k := sum_nonneg (fun k hk => hp k (hA hk))
    have hSubset : (∑ k ∈ A,p k*(z k)^2) ≤ s :=
      (sum_le_sum_of_subset_of_nonneg hA (fun k hk _ => mul_nonneg (hp k hk) (sq_nonneg _))).trans hV
    apply (sq_le_sq₀ (sum_nonneg fun k hk => mul_nonneg (hp k (hA hk)) (abs_nonneg _))
      (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (mul_nonneg hA₀ hs)]
    exact h.trans (mul_le_mul_of_nonneg_left hSubset hA₀)
  have hT := (hCS (S \ T) sdiff_subset).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hTail hs))
  have hF := hCS S (by rfl)
  rw [hMass,one_mul] at hF
  have hRoot : D ≤ √D := by
    apply (sq_le_sq₀ hD (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hD]
    nlinarith only [mul_nonneg hD (sub_nonneg.mpr hD₁)]
  have hT₀ : 0 ≤ ∑ k ∈ S \ T,p k := sum_nonneg fun k hk => hp k (mem_sdiff.mp hk).1
  have hFT : 0 ≤ F S := sum_nonneg fun k hk => mul_nonneg (hp k hk) (abs_nonneg _)
  have hProd : (∑ k ∈ S \ T,p k)*F S ≤ √(D*s) := by
    rw [Real.sqrt_mul hD s]
    exact mul_le_mul (hTail.trans hRoot) hF hFT (Real.sqrt_nonneg _)
  change F (S \ T)+(∑ k ∈ S \ T,p k)*F S ≤ _
  linarith only [hT,hProd]

end Window.Location

namespace Window.Location

open Finset

/-- The Bernstein exponent controls the entire covariance correction
on the growing end band. -/
theorem end_tail_exponential {Ω : Type*} [DecidableEq Ω] (S T : Finset Ω) (p z : Ω → ℝ) (s : ℝ)
    (hs : 1 ≤ s) (hp : ∀ k ∈ S, 0 ≤ p k) (hMass : ∑ k ∈ S,p k = 1)
    (hTail : ∑ k ∈ S \ T,p k ≤ 2*Real.exp (-(1/4:ℝ)*s^(1/3:ℝ)))
    (hV : ∑ k ∈ S,p k*(z k)^2 ≤ s) :
    (∑ k ∈ S \ T,p k*|z k|)+(∑ k ∈ S \ T,p k)*(∑ k ∈ S,p k*|z k|) ≤
      3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ)) := by
  let E := 2*Real.exp (-(1/4:ℝ)*s^(1/3:ℝ))
  let D := min 1 E
  have hD₀ : 0 ≤ D := le_min (by norm_num) (by unfold E; positivity)
  have hD₁ : D ≤ 1 := min_le_left _ _
  have hMass' : ∑ k ∈ S \ T,p k ≤ 1 := by
    rw [← hMass]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun k hk _ => hp k hk)
  have hT' : ∑ k ∈ S \ T,p k ≤ D := le_min hMass' hTail
  have h := end_tail_moments S T p z s D hp hMass hD₀ hD₁ hT' hV
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (min_le_right 1 E) (by linarith only [hs]))) (by norm_num)).trans ?_)
  unfold E
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.exp (-(1/4:ℝ)*s^(1/3:ℝ))) s,
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2)]
  have hExp (z : ℝ) : √(Real.exp z) = Real.exp (z/2) := by
    rw [show Real.exp z = (Real.exp (z/2))^2 by rw [pow_two, ← Real.exp_add]; congr 1; ring,
      Real.sqrt_sq (Real.exp_nonneg _)]
  rw [hExp]
  have h₂ : √(2:ℝ) ≤ 3/2 := by norm_num [Real.sqrt_le_iff]
  have hx : -(1/4:ℝ)*s^(1/3:ℝ)/2 = -(1/8:ℝ)*s^(1/3:ℝ) := by ring
  rw [hx]
  nlinarith only [mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (Real.sqrt_nonneg s) (Real.exp_pos (-(1/8:ℝ)*s^(1/3:ℝ))).le)]

end Window.Location
