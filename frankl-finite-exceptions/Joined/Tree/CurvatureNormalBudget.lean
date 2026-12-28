module

public import Joined.Tree.CurvatureActualVarianceFluctuation
public import Joined.Tree.CurvatureConditionalSampling
public import Joined.Tree.CurvatureProductBudget

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

/-- Squared error scale used in the conditional Gaussian comparisons.
Here eta is the normalized cutoff width, tau the normalized cubic
budget, and rho the error in the two regression coefficients. -/
noncomputable def curvatureNormalError (K η τ ρ : ℝ) : ℝ :=
  η*τ+τ^2+ρ^2*η^2+(1/K)^2

/-- Uniform scalar estimates for the normal comparisons, retaining
the separate population-size denominators in the finite formulas. -/
theorem curvature_normal_variance_budget (K η τ γ m U S Q : ℝ)
    (hK : 0 < K) (hη : 0 ≤ η) (hη' : η ≤ 1) (hτ : 0 ≤ τ)
    (hγ : γ ∈ Set.Icc 0 1) (hm : K ≤ m)
    (hU : U ∈ Set.Icc 0 (2*η)) (hS : S ∈ Set.Icc 0 (8*η^2)) (hQ : Q ∈ Set.Icc 0 (4*τ)) :
    2*γ^2*(U*Q)+2*(γ/m)^2*(U^2*S+3*S^2) ≤ 16*η*τ+448*(1/K)^2 := by
  have hm' : 0 < m := hK.trans_le hm
  have hγm : 0 ≤ γ/m := div_nonneg hγ.1 hm'.le
  have hγm' : γ/m ≤ 1/K :=
    (div_le_div_of_nonneg_right hγ.2 hm'.le).trans (div_le_div_of_nonneg_left zero_le_one hK hm)
  have hγSq : γ^2 ≤ 1 := pow_le_one₀ hγ.1 hγ.2
  have hUQ : U*Q ≤ (2*η)*(4*τ) := mul_le_mul hU.2 hQ.2 hQ.1 (by positivity)
  have hU₂ : U^2 ≤ 4 := by
    calc
      _ ≤ (2 : ℝ)^2 := pow_le_pow_left₀ hU.1 (hU.2.trans (by linarith)) _
      _ = _ := by norm_num
  have hS' : S ≤ 8 := hS.2.trans (by nlinarith only [pow_le_one₀ hη hη' (n := 2)])
  have hS₂ : S^2 ≤ 64 := by
    calc
      _ ≤ (8 : ℝ)^2 := pow_le_pow_left₀ hS.1 hS' _
      _ = _ := by norm_num
  have hUS := mul_le_mul hU₂ hS' hS.1 (by norm_num : (0 : ℝ) ≤ 4)
  have hF : U^2*S+3*S^2 ≤ 224 := by linarith only [hUS,hS₂]
  have hF₀ : 0 ≤ U^2*S+3*S^2 := add_nonneg (mul_nonneg (sq_nonneg _) hS.1) (by positivity)
  have t₁ : 2*γ^2*(U*Q) ≤ 2*1*((2*η)*(4*τ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hγSq (by norm_num)) hUQ
      (mul_nonneg hU.1 hQ.1) (by norm_num)
  have t₂ : 2*(γ/m)^2*(U^2*S+3*S^2) ≤ 2*(1/K)^2*224 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγm hγm' 2) (by norm_num)) hF hF₀ (by positivity)
  linarith only [t₁,t₂]

/-- Bounds for the cubic terms and deterministic variance term
when two parts are compared. -/
theorem curvature_normal_linear_budget (K η τ C : ℝ)
    (hK : 0 < K) (hη : 0 ≤ η) (hη' : η ≤ 1) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (m₁ m₂ v₁ v₂ q₁ q₂ : ℝ) (hm₁ : K ≤ m₁) (hm₂ : K ≤ m₂)
    (hv₁ : v₁ ∈ Set.Icc 0 (8*η^2)) (hv₂ : v₂ ∈ Set.Icc 0 (8*η^2))
    (hq₁ : q₁ ∈ Set.Icc 0 (4*τ)) (hq₂ : q₂ ∈ Set.Icc 0 (4*τ)) :
    (C*((8*q₁+v₁/m₁)+(8*q₂+v₂/m₂)))^2 ≤ 8192*C^2*(τ^2+(1/K)^2) := by
  have hv (m v : ℝ) (hm : K ≤ m) (hv : v ∈ Set.Icc 0 (8*η^2)) : v/m ≤ 8/K :=
    (div_le_div_of_nonneg_right (hv.2.trans (by nlinarith only [pow_le_one₀ hη hη' (n := 2)]))
      (hK.trans_le hm).le).trans (div_le_div_of_nonneg_left (by norm_num) hK hm)
  have ht : (8*q₁+v₁/m₁)+(8*q₂+v₂/m₂) ≤ 64*(τ+1/K) := by
    have hInv : 0 ≤ 1/K := by positivity
    have ha := hv m₁ v₁ hm₁ hv₁
    have hb := hv m₂ v₂ hm₂ hv₂
    simp only [div_eq_mul_inv,one_mul] at ha hb hInv ⊢
    linarith only [hq₁.2,hq₂.2,ha,hb,hInv]
  have ht₀ : 0 ≤ C*((8*q₁+v₁/m₁)+(8*q₂+v₂/m₂)) := by
    have hm₁' := hK.trans_le hm₁
    have hm₂' := hK.trans_le hm₂
    exact mul_nonneg hC (add_nonneg (add_nonneg (by have := hq₁.1; positivity)
      (div_nonneg hv₁.1 hm₁'.le)) (add_nonneg (by have := hq₂.1; positivity)
      (div_nonneg hv₂.1 hm₂'.le)))
  have hh := pow_le_pow_left₀ ht₀ (mul_le_mul_of_nonneg_left ht hC) 2
  refine hh.trans ?_
  have he : (τ+1/K)^2 ≤ 2*(τ^2+(1/K)^2) := by nlinarith only [sq_nonneg (τ-1/K)]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 4096*C^2 by positivity)
  calc
    _ = (4096*C^2)*(τ+1/K)^2 := by ring
    _ ≤ _ := h.trans_eq (by ring)

/-- The variance and mean replacements in the Gaussian references
are bounded by the same squared odds-error budget. -/
theorem curvature_reference_odds_budget (η ρ a b₁ b₂ v₁ v₂ : ℝ)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hρ : 0 ≤ ρ)
    (ha : a ∈ Set.Icc 0 1) (hb₁ : b₁ ∈ Set.Icc 0 1) (hb₂ : b₂ ∈ Set.Icc 0 1)
    (hd₁ : |b₁-a| ≤ ρ) (hd₂ : |b₂-a| ≤ ρ)
    (hv₁ : v₁ ∈ Set.Icc 0 (8*η^2)) (hv₂ : v₂ ∈ Set.Icc 0 (8*η^2)) :
    (b₁-a)^2*v₁+(b₂-a)^2*v₂ ≤ 16*ρ^2*η^2 ∧
    (((1-b₁^2)*v₁+(1-b₂^2)*v₂)-(1-a^2)*(v₁+v₂))^2 ≤ 1024*ρ^2*η^2 ∧
    (((1+b₁)/2*v₁+(1+b₂)/2*v₂)-(1+a)/2*(v₁+v₂))^2 ≤ 64*ρ^2*η^2 := by
  have hsq (b v : ℝ) (hD : |b-a| ≤ ρ) (hv : v ∈ Set.Icc 0 (8*η^2)) :
      (b-a)^2*v ≤ ρ^2*(8*η^2) := by
    have he := pow_le_pow_left₀ (abs_nonneg (b-a)) hD 2
    rw [sq_abs] at he
    exact mul_le_mul he hv.2 hv.1 (sq_nonneg _)
  have hη₂ : η^2 ≤ 1 := pow_le_one₀ hη hη'
  refine ⟨(add_le_add (hsq b₁ v₁ hd₁ hv₁) (hsq b₂ v₂ hd₂ hv₂)).trans_eq (by ring),?_,?_⟩
  have ht (b v : ℝ) (hb : b ∈ Set.Icc 0 1) (hD : |b-a| ≤ ρ) (hv : v ∈ Set.Icc 0 (8*η^2)) :
      |(a^2-b^2)*v| ≤ 16*ρ*η^2 := by
    rw [show a^2-b^2 = -(b-a)*(a+b) by ring,abs_mul,abs_mul,abs_neg,
      abs_of_nonneg (add_nonneg ha.1 hb.1),abs_of_nonneg hv.1]
    exact (mul_le_mul (mul_le_mul hD (by linarith only [ha.2,hb.2]) (add_nonneg ha.1 hb.1) hρ)
      hv.2 hv.1 (by positivity : 0 ≤ ρ*2)).trans_eq (by ring)
  · have H : |((1-b₁^2)*v₁+(1-b₂^2)*v₂)-(1-a^2)*(v₁+v₂)| ≤ 32*ρ*η^2 := by
      rw [show ((1-b₁^2)*v₁+(1-b₂^2)*v₂)-(1-a^2)*(v₁+v₂) =
        (a^2-b₁^2)*v₁+(a^2-b₂^2)*v₂ by ring]
      exact (abs_add_le ..).trans ((add_le_add (ht b₁ v₁ hb₁ hd₁ hv₁)
        (ht b₂ v₂ hb₂ hd₂ hv₂)).trans_eq (by ring))
    have hh := pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs] at hh
    refine hh.trans ?_
    calc
      _ = (1024*ρ^2*η^2)*η^2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hη₂
  · have H : |((1+b₁)/2*v₁+(1+b₂)/2*v₂)-(1+a)/2*(v₁+v₂)| ≤ 8*ρ*η^2 := by
      rw [show ((1+b₁)/2*v₁+(1+b₂)/2*v₂)-(1+a)/2*(v₁+v₂) =
        ((b₁-a)*v₁+(b₂-a)*v₂)/2 by ring,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hQ (b v : ℝ) (hd : |b-a| ≤ ρ) (hv : v ∈ Set.Icc 0 (8*η^2)) :
          |(b-a)*v| ≤ ρ*(8*η^2) := by
        rw [abs_mul,abs_of_nonneg hv.1]
        exact mul_le_mul hd hv.2 hv.1 hρ
      exact (div_le_div_of_nonneg_right ((abs_add_le ..).trans
        (add_le_add (hQ b₁ v₁ hd₁ hv₁) (hQ b₂ v₂ hd₂ hv₂))) (by norm_num)).trans_eq (by ring)
    have hh := pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs] at hh
    refine hh.trans ?_
    calc
      _ = (64*ρ^2*η^2)*η^2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hη₂

end WindowTree
