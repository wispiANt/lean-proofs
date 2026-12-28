module

public import Joined.Tree.CurvatureExactMeanL2
public import Joined.Tree.CurvatureNormalPartData
public import Joined.Tree.CurvatureNormalReferences
public import Joined.Tree.CurvatureScoreProducts

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 1000000 in
/-- The squared conditional disjoint-partner error on the normalized
central window, with any offset between zero and the observed score. -/
theorem curvature_normal_disjoint_budget (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (f f₁ f₂ f₃ : ℝ → ℝ) (D : ℝ), 0 ≤ D →
      (∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x) →
      (∀ x, |f₁ x| ≤ A*(1+|x|) ∧ |f₂ x| ≤ A ∧ |f₃ x| ≤ A) →
      (∀ x, |f x| ≤ D*(1+|x|)^2) →
    ∀ (n k : Fin 2 → ℕ) (hk : ∀ i, 0 < k i) (hn : ∀ i, 2*k i+1 ≤ n i)
      (c : (i : Fin 2) → Fin (n i) → ℝ) (hc : ∀ i, Centered (c i))
      (κ η τ ρ a θ : ℝ), 1 ≤ κ → (∀ i, κ ≤ k i) → η ∈ Set.Icc 0 1 → 0 ≤ τ → 0 ≤ ρ →
      a ∈ Set.Icc 0 1 → θ ∈ Set.Icc 0 1 → (∀ i j, |c i j| ≤ 2*η) →
      (∀ i, ((k i : ℝ)/n i)*(∑ j, |c i j|^3) ≤ 2*τ) →
      (∀ i, ((k i : ℝ)/n i)*(∑ j, (c i j)^2) ≤ 4*η^2) →
      (∀ i, |(k i : ℝ)/((n i : ℝ)-k i)-a| ≤ ρ) →
    let S (i : Fin 2) := slice (n i) (k i)
    let x (U : (i : Fin 2) → Row (n i)) := ∑ i, score (c i) (U i)
    let v := ∑ i, (𝔼 U ∈ S i, (score (c i) U)^2)
    let F (U : (i : Fin 2) → Row (n i)) :=
      𝔼 X ∈ Fintype.piFinset (fun i => ((univ : Row (n i)) \ U i).powersetCard (k i)), f (θ*x U+x X)
    (𝔼 U ∈ Fintype.piFinset S,
      (F U-gaussianMean (Real.sqrt ((1-a^2)*v)) (fun z => f ((θ-a)*x U+z)))^2) ≤
      C*curvatureNormalError κ η τ ρ := by
  obtain ⟨C,hC,H⟩ := curvature_disjoint_product_shifted_l2_exact A hA
  let B := 100000*(C+A+1)^2
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B,hB,?_⟩
  intro f f₁ f₂ f₃ D hD hf hb hg n k hk hn c hc κ η τ ρ a θ hκ hκk hη hτ hρ ha hθ hCoef hCub hVar hOdds S x v F
  have hκ₀ : 0 < κ := by linarith only [hκ]
  have hk' (i : Fin 2) : k i ≤ n i := by have := hn i; omega
  let E (i : Fin 2) := 𝔼 U ∈ S i, (score (c i) U)^2
  let V (i : Fin 2) := (k i : ℝ)/n i*(∑ j, (c i j)^2)
  let Q (i : Fin 2) := (k i : ℝ)/n i*(∑ j, |c i j|^3)
  let m (i : Fin 2) := (n i : ℝ)-k i
  let b (i : Fin 2) := (k i : ℝ)/m i
  let vD (i : Fin 2) := (1-(b i)^2)*E i
  let qD (i : Fin 2) := b i*(∑ j, |c i j|^3)
  let γ (i : Fin 2) := (k i : ℝ)*(m i-k i)/(m i*(m i-1))
  let eV (i : Fin 2) := 2*(γ i)^2*((k i : ℝ)/n i*(2*η)*(∑ j, |c i j|^3))+2*(γ i/m i)^2*((2*η)^2*V i+3*(V i)^2)
  let Z (i : Fin 2) := score (c i)
  let μ (U : (i : Fin 2) → Row (n i)) := θ*x U-∑ i, b i*Z i (U i)
  have hEc (i : Fin 2) := curvature_score_part_moments (hk i) (hk' i) (c i) (hc i) (2*η) (hCoef i)
  have hV₀ (i : Fin 2) : V i ∈ Set.Icc 0 (4*η^2) := ⟨by dsimp only [V]; positivity,hVar i⟩
  have hQ₀ (i : Fin 2) : Q i ∈ Set.Icc 0 (2*τ) := ⟨by dsimp only [Q]; positivity,hCub i⟩
  have hU : (2*η) ∈ Set.Icc 0 (2*η) := ⟨mul_nonneg (by norm_num) hη.1,le_rfl⟩
  have hPart (i : Fin 2) := curvature_normal_part_data (n i) (k i) (hk i) (hn i) κ η τ
    (2*η) (V i) (Q i) hκ₀ (hκk i) hη hτ hU (hV₀ i) (hQ₀ i) (E i) (hEc i).2.1 (hEc i).2.2.1
  have hM (i : Fin 2) : κ ≤ m i := (hPart i).1
  have hbb (i : Fin 2) : b i ∈ Set.Icc 0 1 := (hPart i).2.2.1
  have hvD (i : Fin 2) : vD i ∈ Set.Icc 0 (8*η^2) := (hPart i).2.2.2.1
  have hqD (i : Fin 2) : qD i ∈ Set.Icc 0 (4*τ) := by
    have h := (hPart i).2.2.2.2.2.1
    have hk₀ : (k i : ℝ) ≠ 0 := by exact_mod_cast (hk i).ne'
    have hn₀ : (n i : ℝ) ≠ 0 := by exact_mod_cast (show n i ≠ 0 by have := hn i; omega)
    change (b i*((n i : ℝ)/k i)*Q i) ∈ _ at h
    have he : b i*((n i : ℝ)/k i)*Q i = qD i := by dsimp only [Q,qD]; field_simp
    rwa [he] at h
  have heV (i : Fin 2) : eV i ≤ 16*η*τ+448*(1/κ)^2 := by
    refine le_trans (le_of_eq ?_) (hPart i).2.2.2.2.2.2.1
    dsimp only [eV,Q,γ,m,V]
    ring
  have heV₀ (i : Fin 2) : 0 ≤ eV i := by
    have hη₀ := hη.1
    have hQ := (hQ₀ i).1
    have hV := (hV₀ i).1
    dsimp only [eV]
    positivity
  have he := H f f₁ f₂ f₃ hf (fun j => (hb j).2) ⟨D,hD,hg⟩ 2 n k hk hn c hc (2*η) hU.1 hCoef
    (fun U => θ*x U)
  dsimp only at he
  simp only [Window.expectation,← expect_eq_sum_div_card] at he
  change (𝔼 U ∈ Fintype.piFinset S, (F U-gaussianMean (Real.sqrt (∑ i, vD i)) (fun z => f (μ U+z)))^2) ≤
    2*(C*(∑ i, (8*qD i+vD i/m i)))^2+
      2*(2 : ℝ)*(∑ i, (C/m i+A/2)^2*eV i) at he
  have hlin : (C*(∑ i, (8*qD i+vD i/m i)))^2 ≤ 8192*C^2*(τ^2+(1/κ)^2) := by
    rw [Fin.sum_univ_two]
    exact curvature_normal_linear_budget κ η τ C hκ₀ hη.1 hη.2 hτ hC.le (m 0) (m 1)
      (vD 0) (vD 1) (qD 0) (qD 1) (hM 0) (hM 1) (hvD 0) (hvD 1) (hqD 0) (hqD 1)
  have hvar (i : Fin 2) : (C/m i+A/2)^2*eV i ≤ 448*(C+A)^2*(η*τ+(1/κ)^2) := by
    have hCm : 0 ≤ C/m i := div_nonneg hC.le (hκ₀.trans_le (hM i)).le
    have hc₁ : C/m i+A/2 ≤ C/m i+A := by linarith only [hA]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc₁ 2) (heV₀ i)).trans
      (curvature_normal_moment_cost κ η τ C A (m i) (eV i) hκ hη.1 hτ hC.le hA.le (hM i) (heV₀ i) (heV i))
  let ε := 16384*C^2*(τ^2+(1/κ)^2)+3584*(C+A)^2*(η*τ+(1/κ)^2)
  have hFirst := he.trans (show _ ≤ ε from by
    have hs' : (∑ i, (C/m i+A/2)^2*eV i) ≤ 2*(448*(C+A)^2*(η*τ+(1/κ)^2)) := by
      rw [Fin.sum_univ_two]
      linarith only [hvar 0,hvar 1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hlin (by norm_num : 0 ≤ (2 : ℝ)))
      (mul_le_mul_of_nonneg_left hs' (by norm_num : 0 ≤ (2 : ℝ)*2))).trans_eq (by dsimp only [ε]; ring))
  have hS (i : Fin 2) : (S i).Nonempty := powersetCard_nonempty.mpr (by simpa using hk' i)
  have hη₂ : η^2 ≤ 1 := pow_le_one₀ hη.1 hη.2
  have hW (i : Fin 2) : (𝔼 U ∈ S i, (Z i U)^4) ≤ 64*η^2 := by
    refine (hEc i).2.2.2.trans ?_
    change (2*η)^2*V i+3*(V i)^2 ≤ _
    have hh := mul_le_mul_of_nonneg_left (hV₀ i).2 (sq_nonneg (2*η))
    have hh' := pow_le_pow_left₀ (hV₀ i).1 (hV₀ i).2 2
    have hη₄ := mul_le_of_le_one_left (sq_nonneg η) hη₂
    nlinarith only [hh,hh',hη₄]
  have hE (i : Fin 2) : (𝔼 U ∈ S i, (Z i U)^2) ≤ 4*η^2 := (hEc i).2.2.1.trans (hV₀ i).2
  obtain ⟨hW₂,hW₄⟩ := curvature_score_product_absolute_moments S hS Z _ _ hE hW
  have hv (i : Fin 2) : E i ∈ Set.Icc 0 (8*η^2) :=
    ⟨(hEc i).2.1,(hE i).trans (by nlinarith only [sq_nonneg η])⟩
  have H' := curvature_normal_disjoint_reference S hS f f₁ f₂ f₃ A D hA hD hf hb hg F Z E b η ρ a θ ε hη hρ ha hθ
    hv hbb hOdds (hW₂.trans_eq (by ring)) (hW₄.trans_eq (by ring)) hFirst
  refine H'.trans ?_
  dsimp only [B,ε,curvatureNormalError]
  have h0 := mul_nonneg hη.1 hτ
  have hT₁ : C^2 ≤ (C+A+1)^2 := pow_le_pow_left₀ hC.le (by linarith only [hA]) 2
  have hT₂ : (C+A)^2 ≤ (C+A+1)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hT₃ : A^2 ≤ (C+A+1)^2 := pow_le_pow_left₀ hA.le (by linarith only [hC]) 2
  nlinarith only [mul_le_mul_of_nonneg_right hT₁ (show 0 ≤ τ^2+(1/κ)^2 by positivity),
    mul_le_mul_of_nonneg_right hT₂ (show 0 ≤ η*τ+(1/κ)^2 by positivity),
    mul_le_mul_of_nonneg_right hT₃ (show 0 ≤ ρ^2*η^2 by positivity),
    mul_nonneg (sq_nonneg (C+A+1)) h0,mul_nonneg (sq_nonneg (C+A+1)) (sq_nonneg τ),
    mul_nonneg (sq_nonneg (C+A+1)) (sq_nonneg (1/κ)),
    mul_nonneg (sq_nonneg (C+A+1)) (show 0 ≤ ρ^2*η^2 by positivity)]

end WindowTree
