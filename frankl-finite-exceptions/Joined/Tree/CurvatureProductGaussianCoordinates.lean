module

public import Joined.Tree.CurvatureNormalDisjointBudget
public import Joined.Tree.CurvatureNormalHalfBudget
public import Joined.Tree.CurvatureTwoPartCoordinates

@[expose] public section

open Finset Window WindowRanks LastTools
open scoped BigOperators

namespace WindowTree

/-- Evaluate a normalized disjoint partner comparison in the two
actual slice coordinates. -/
theorem curvature_disjoint_coord_comparison (A : ℝ) (hA : 0 < A) :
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
    let v := ∑ i, (𝔼 U ∈ slice (n i) (k i), (score (c i) U)^2)
    let x (U : Row (n 0)) (V : Row (n 1)) := score (c 0) U+score (c 1) V
    let F (U : Row (n 0)) (V : Row (n 1)) :=
      𝔼 X ∈ Uᶜ.powersetCard (k 0), 𝔼 Y ∈ Vᶜ.powersetCard (k 1), f (θ*x U V+x X Y)
    (𝔼 U ∈ slice (n 0) (k 0), 𝔼 V ∈ slice (n 1) (k 1),
      (F U V-gaussianMean (Real.sqrt ((1-a^2)*v)) (fun z => f ((θ-a)*x U V+z)))^2) ≤
      C*curvatureNormalError κ η τ ρ := by
  obtain ⟨C,hC,H⟩ := curvature_normal_disjoint_budget A hA
  refine ⟨C,hC,?_⟩
  intro f f₁ f₂ f₃ D hD hf hb hg n k hk hn c hc κ η τ ρ a θ hκ hκk hη hτ hρ ha hθ hCoef hCub hVar hOdds v x F
  have he := H f f₁ f₂ f₃ D hD hf hb hg n k hk hn c hc κ η τ ρ a θ hκ hκk hη hτ hρ ha hθ hCoef hCub hVar hOdds
  dsimp only at he
  have hsum (X : (i : Fin 2) → Row (n i)) : (∑ i, score (c i) (X i)) = x (X 0) (X 1) := Fin.sum_univ_two _
  simp only [hsum] at he
  have heq (U : (i : Fin 2) → Row (n i)) :
      (𝔼 X ∈ Fintype.piFinset (fun i => ((univ : Row (n i)) \ U i).powersetCard (k i)),
        f (θ*x (U 0) (U 1)+x (X 0) (X 1))) = F (U 0) (U 1) := by
    exact curvature_pi_two_expect_product (fun i => ((univ : Row (n i)) \ U i).powersetCard (k i))
      (fun X Y => f (θ*x (U 0) (U 1)+x X Y))
  change (𝔼 U ∈ Fintype.piFinset (fun i => slice (n i) (k i)),
    ((𝔼 X ∈ Fintype.piFinset (fun i => ((univ : Row (n i)) \ U i).powersetCard (k i)),
        f (θ*x (U 0) (U 1)+x (X 0) (X 1)))-
      gaussianMean (Real.sqrt ((1-a^2)*v)) (fun z => f ((θ-a)*x (U 0) (U 1)+z)))^2) ≤ _ at he
  simp only [heq] at he
  exact (curvature_pi_two_expect_product (fun i => slice (n i) (k i))
    (fun X Y => (F X Y-gaussianMean (Real.sqrt ((1-a^2)*v)) (fun z => f ((θ-a)*x X Y+z)))^2)).symm.trans_le he

/-- Evaluate the half-union comparison in the actual two aggregate
coordinates. -/
theorem curvature_half_coord_comparison (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (f f₁ f₂ f₃ : ℝ → ℝ) (D : ℝ), 0 ≤ D →
      (∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x) →
      (∀ x, |f₁ x| ≤ A*(1+|x|) ∧ |f₂ x| ≤ A ∧ |f₃ x| ≤ A) →
      (∀ x, |f x| ≤ D*(1+|x|)^2) →
    ∀ (n k : Fin 2 → ℕ) (hk : ∀ i, 0 < k i) (hn : ∀ i, 2*k i+1 ≤ n i)
      (c : (i : Fin 2) → Fin (n i) → ℝ) (hc : ∀ i, Centered (c i))
      (κ η τ ρ a : ℝ), 1 ≤ κ → (∀ i, κ ≤ k i) → η ∈ Set.Icc 0 1 → 0 ≤ τ → 0 ≤ ρ →
      a ∈ Set.Icc 0 1 → (∀ i j, |c i j| ≤ 2*η) →
      (∀ i, ((k i : ℝ)/n i)*(∑ j, |c i j|^3) ≤ 2*τ) →
      (∀ i, ((k i : ℝ)/n i)*(∑ j, (c i j)^2) ≤ 4*η^2) →
      (∀ i, |(k i : ℝ)/((n i : ℝ)-k i)-a| ≤ ρ) →
    let v := ∑ i, (𝔼 U ∈ slice (n i) (k i), (score (c i) U)^2)
    let x (U : Row (n 0)) (V : Row (n 1)) := score (c 0) U+score (c 1) V
    let F := curvatureActualHalfUnion (K := k 0) (g := k 1) (fun U V => f (x U V))
    (𝔼 U ∈ slice (n 0) (2*k 0), 𝔼 V ∈ slice (n 1) (2*k 1),
      (F U V-2*gaussianMean (Real.sqrt (((1+a)/2)*v)) (fun z => f (x U V/2+z)))^2) ≤
      C*curvatureNormalError κ η τ ρ := by
  obtain ⟨C,hC,H⟩ := curvature_normal_half_budget A hA
  refine ⟨C,hC,?_⟩
  intro f f₁ f₂ f₃ D hD hf hb hg n k hk hn c hc κ η τ ρ a hκ hκk hη hτ hρ ha hCoef hCub hVar hOdds v x F
  have he := H f f₁ f₂ f₃ D hD hf hb hg n k hk hn c hc κ η τ ρ a hκ hκk hη hτ hρ ha hCoef hCub hVar hOdds
  dsimp only at he
  have hsum (X : (i : Fin 2) → Row (n i)) : (∑ i, score (c i) (X i)) = x (X 0) (X 1) := Fin.sum_univ_two _
  simp only [hsum] at he
  have heq (U : (i : Fin 2) → Row (n i)) :
      (𝔼 X ∈ Fintype.piFinset (fun i => (U i).powersetCard (k i)),
        (f (x (X 0) (X 1))+f (x (U 0 \ X 0) (U 1 \ X 1)))) = F (U 0) (U 1) := by
    exact curvature_pi_two_expect_product (fun i => (U i).powersetCard (k i))
      (fun X Y => f (x X Y)+f (x (U 0 \ X) (U 1 \ Y)))
  change (𝔼 U ∈ Fintype.piFinset (fun i => slice (n i) (2*k i)),
    ((𝔼 X ∈ Fintype.piFinset (fun i => (U i).powersetCard (k i)),
        (f (x (X 0) (X 1))+f (x (U 0 \ X 0) (U 1 \ X 1))))-
      2*gaussianMean (Real.sqrt (((1+a)/2)*v)) (fun z => f (x (U 0) (U 1)/2+z)))^2) ≤ _ at he
  simp only [heq] at he
  exact (curvature_pi_two_expect_product (fun i => slice (n i) (2*k i))
    (fun X Y => (F X Y-2*gaussianMean (Real.sqrt (((1+a)/2)*v)) (fun z => f (x X Y/2+z)))^2)).symm.trans_le he

end WindowTree
