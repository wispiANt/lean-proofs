module

public import Joined.Tree.CurvatureGrowthReference
public import Joined.Tree.CurvatureNormalBudget

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

/-- Move the two regression coefficients to their common value.
The arbitrary offset multiplier covers both the partner test and
the aggregate test evaluated at the sum of the scores. -/
theorem curvature_normal_disjoint_reference {Ω : Fin 2 → Type*} [∀ i, DecidableEq (Ω i)]
    (S : (i : Fin 2) → Finset (Ω i)) (hS : ∀ i, (S i).Nonempty)
    (f f₁ f₂ f₃ : ℝ → ℝ) (A D : ℝ) (hA : 0 < A) (hD : 0 ≤ D)
    (hf : ∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x)
    (hb : ∀ x, |f₁ x| ≤ A*(1+|x|) ∧ |f₂ x| ≤ A ∧ |f₃ x| ≤ A)
    (hg : ∀ x, |f x| ≤ D*(1+|x|)^2)
    (F : ((i : Fin 2) → Ω i) → ℝ) (Z : (i : Fin 2) → Ω i → ℝ) (v b : Fin 2 → ℝ)
    (η ρ a θ ε : ℝ) (hη : η ∈ Set.Icc 0 1) (hρ : 0 ≤ ρ)
    (ha : a ∈ Set.Icc 0 1) (hθ : θ ∈ Set.Icc 0 1)
    (hv : ∀ i, v i ∈ Set.Icc 0 (8*η^2)) (hb₀ : ∀ i, b i ∈ Set.Icc 0 1)
    (hd : ∀ i, |b i-a| ≤ ρ)
    (hW₂ : (𝔼 X ∈ Fintype.piFinset S, (|Z 0 (X 0)|+|Z 1 (X 1)|)^2) ≤ 16*η^2)
    (hW₄ : (𝔼 X ∈ Fintype.piFinset S, (|Z 0 (X 0)|+|Z 1 (X 1)|)^4) ≤ 1024*η^2) :
    let V := ∑ i, (1-(b i)^2)*v i
    let W := (1-a^2)*(∑ i, v i)
    let μ (X : (i : Fin 2) → Ω i) := θ*(∑ i, Z i (X i))-(∑ i, b i*Z i (X i))
    let ν (X : (i : Fin 2) → Ω i) := (θ-a)*(∑ i, Z i (X i))
    (𝔼 X ∈ Fintype.piFinset S, (F X-gaussianMean (Real.sqrt V) (fun z => f (μ X+z)))^2) ≤ ε →
    (𝔼 X ∈ Fintype.piFinset S, (F X-gaussianMean (Real.sqrt W) (fun z => f (ν X+z)))^2) ≤
      2*ε+45000*A^2*ρ^2*η^2 := by
  intro V W μ ν hε
  have hp : (Fintype.piFinset S).Nonempty := by
    choose x hx using hS
    exact ⟨x,Fintype.mem_piFinset.mpr hx⟩
  have hV : 0 ≤ V := sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (hb₀ i).1 (hb₀ i).2)) (hv i).1
  have hW : 0 ≤ W := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ha.1 ha.2))
    (sum_nonneg fun i _ => (hv i).1)
  have hV₁ : Real.sqrt V ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num : 0 ≤ (4 : ℝ))]
    have ht (i : Fin 2) : (1-(b i)^2)*v i ≤ 8*η^2 :=
      (mul_le_of_le_one_left (hv i).1 (by linarith only [sq_nonneg (b i)])).trans (hv i).2
    have hη₂ : η^2 ≤ 1 := pow_le_one₀ hη.1 hη.2
    dsimp only [V]
    rw [Fin.sum_univ_two]
    linarith only [ht 0,ht 1,hη₂]
  let B (X : (i : Fin 2) → Ω i) := |Z 0 (X 0)|+|Z 1 (X 1)|
  have hPoint (X : (i : Fin 2) → Ω i) (_ : X ∈ Fintype.piFinset S) :
      |μ X| ≤ B X ∧ |ν X| ≤ B X ∧ |μ X-ν X| ≤ ρ*B X := by
    have hθb (t : ℝ) (ht : t ∈ Set.Icc 0 1) : |θ-t| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hθ.1,ht.2],by linarith only [hθ.2,ht.1]⟩
    have hAbs (p q x : ℝ) (hp : |p| ≤ q) (hq : |x| ≤ q) (t s : ℝ) :
        |p*t+x*s| ≤ q*(|t|+|s|) := by
      rw [mul_add]
      exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hp (abs_nonneg _))
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)))
    have hm : μ X = (θ-b 0)*Z 0 (X 0)+(θ-b 1)*Z 1 (X 1) := by
      simp only [μ,Fin.sum_univ_two]
      ring
    have hn : ν X = (θ-a)*Z 0 (X 0)+(θ-a)*Z 1 (X 1) := by
      simp only [ν,Fin.sum_univ_two,mul_add]
    have hΔ : μ X-ν X = (a-b 0)*Z 0 (X 0)+(a-b 1)*Z 1 (X 1) := by rw [hm,hn]; ring
    have hδ (i : Fin 2) : |a-b i| ≤ ρ := by rw [abs_sub_comm]; exact hd i
    refine ⟨?_,?_,?_⟩
    · rw [hm,← one_mul (B X)]
      exact hAbs _ _ _ (hθb _ (hb₀ 0)) (hθb _ (hb₀ 1)) _ _
    · rw [hn,← one_mul (B X)]
      exact hAbs _ _ _ (hθb _ ha) (hθb _ ha) _ _
    · rw [hΔ]
      exact hAbs _ _ _ (hδ 0) (hδ 1) _ _
  have hh := curvature_growth_reference_l2 (Fintype.piFinset S) hp f f₁ f₂ f₃ A D hA hD hf hb hg
    F μ ν B ρ (Real.sqrt V) (Real.sqrt W) hρ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hV₁ hPoint
  dsimp only at hh
  rw [Real.sq_sqrt hV,Real.sq_sqrt hW] at hh
  have hvΔ : (V-W)^2 ≤ 1024*ρ^2*η^2 := by
    dsimp only [V,W]
    rw [Fin.sum_univ_two,Fin.sum_univ_two]
    exact (curvature_reference_odds_budget η ρ a (b 0) (b 1) (v 0) (v 1) hη.1 hη.2 hρ
      ha (hb₀ 0) (hb₀ 1) (hd 0) (hd 1) (hv 0) (hv 1)).2.1
  calc
    _ ≤ 2*ε + 648*A^2*ρ^2*(16*η^2) + 32*A^2*ρ^2*(1024*η^2) + A^2*(1024*ρ^2*η^2) :=
      hh.trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hε (by norm_num))
        (mul_le_mul_of_nonneg_left hW₂ (by positivity))) (mul_le_mul_of_nonneg_left hW₄ (by positivity)))
        (mul_le_mul_of_nonneg_left hvΔ (sq_nonneg _)))
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg A) (sq_nonneg ρ)) (sq_nonneg η)]

end WindowTree
