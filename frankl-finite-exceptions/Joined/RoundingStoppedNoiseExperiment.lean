module

public import Joined.MatchingOrderEnergyBounds
public import Joined.MatchingSliceDirichletLaw
public import Joined.PairRoundingProductLaw
public import Joined.RoundingPrefixExpectations
public import Joined.RoundingStoppedNoiseBound

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 1300000 in
/-- Integrating the stopped bound over the actual joint matching
and private coin gives the separate terminal Dirichlet estimates
and the two linear recentering costs. -/
theorem rounding_stopped_noise_experiment {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    {J : Type*} [Fintype J] (F : J → HiddenField a) (W : ℕ)
    (hW : 2 ≤ b.K-W ∧ 2 ≤ b.g-W) (hK : 2*(b.K+W) ≤ b.m) (hG : 2*(b.g+W) ≤ b.N)
    (hFitI : ∀ j, HiddenFieldMode.rec (motive := fun _ => Prop)
      (b.K+W ≤ (F j).insideSize) (b.K+W+(F j).insideSize ≤ b.m) (F j).mode)
    (hFitO : ∀ j, HiddenFieldMode.rec (motive := fun _ => Prop)
      (b.g+W ≤ (F j).outsideSize) (b.g+W+(F j).outsideSize ≤ b.N) (F j).mode)
    (hCut : ∀ o u, |f.cutoff o u| ≤ (W : ℤ))
    (β : ℝ) (v : Fin a.n → ℝ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    let k := b.K+W
    let l := b.g+W
    let d₁ (x : Fin b.m) := v (rankPairInside b hm x)
    let d₂ (x : Fin b.N) := v (rankPairOutside b hm x)
    let r := roundingTerminalResidual b hm F W β d₁ d₂
    let D := Real.sqrt (𝔼 V ∈ slice b.N l, 𝔼 U ∈ slice b.m k, (r U V)^2)
    let I := Real.sqrt (𝔼 V ∈ slice b.N l, 𝔼 U ∈ slice b.m k,
      (hiddenExchangeSum (fun X => r X V) U)^2)
    let O := Real.sqrt (𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l,
      (hiddenExchangeSum (r U) V)^2)
    let Z (o : ChainOrders b) := score v ((chainOfOrders o).row 0)
    let Φ (X : Row a.n) := ∑ j, (F j).value b X
    let E (o σ : ChainOrders b) (u : Fin f.count) :=
      let o' := pairRoundingRelabel o σ
      let s := max (f.cutoff o u) (f.cutoff o' u)
      Φ ((chainOfOrders o').row s)-Φ ((chainOfOrders o).row s)-(Z o'-Z o)
    (∑ x : PairRoundingOutcome b f.count, pairRoundingOutcomeWeight f p x*
      (E x.1 x.2.2.1 x.2.2.2)^2) ≤
      48*(2*(2*p/(b.m : ℝ)*D*I)+2*(2*p/(b.N : ℝ)*D*O))+
      3*((512*(W : ℝ)/(b.m : ℝ))*(4*p*(∑ x, (d₁ x)^2)))+
      3*((512*(W : ℝ)/(b.N : ℝ))*(4*p*(∑ x, (d₂ x)^2))) := by
  classical
  intro k l d₁ d₂ r D I O Z Φ E
  let A := Equiv.Perm (Fin b.m)
  let B := Equiv.Perm (Fin b.N)
  let B₁ (σ : A) (t : ℕ) (o : A) :=
    (((b.m-b.K : ℕ) : ℝ)/((b.m-t : ℕ) : ℝ))*score (fun x => d₁ (σ x)-d₁ x) (orderedPrefix o t)
  let B₂ (τ : B) (t : ℕ) (o : B) :=
    (((b.N-b.g : ℕ) : ℝ)/((b.N-t : ℕ) : ℝ))*score (fun x => d₂ (τ x)-d₂ x) (orderedPrefix o t)
  let I₀ (σ : A) :=
    𝔼 o : A, ((range (2*W+1)).sup' nonempty_range_add_one fun j =>
      |B₁ σ (b.K-W+j) o-B₁ σ b.K o|)^2
  let O₀ (τ : B) :=
    𝔼 q : B, ((range (2*W+1)).sup' nonempty_range_add_one fun j =>
      |B₂ τ (b.g-W+j) q-B₂ τ b.g q|)^2
  let G (σ : A) (τ : B) (U : Row b.m) (V : Row b.N) :=
    (r (U.map σ.toEmbedding) (V.map τ.toEmbedding)-r U V)^2
  let N (σ : A) (τ : B) :=
    𝔼 U : SlicePoint b.m k, 𝔼 V : SlicePoint b.N l, G σ τ U.val V.val
  have hk : k ≤ b.m := by dsimp [k]; omega
  have hl : l ≤ b.N := by dsimp [l]; omega
  have hK' : b.K+W < b.m := by have H := hW.1; omega
  have hG' : b.g+W < b.N := by have H := hW.2; omega
  have hB (σ : ChainOrders b) (u : Fin f.count) :
      (𝔼 o : ChainOrders b, (E o σ u)^2) ≤ 48*N σ.1 σ.2+3*I₀ σ.1+3*O₀ σ.2 := by
    let s (o : ChainOrders b) := max (f.cutoff o u) (f.cutoff (pairRoundingRelabel o σ) u)
    have hs (o : ChainOrders b) : |s o| ≤ (W : ℤ) := by
      have H := abs_le.mp (hCut o u)
      have H' := abs_le.mp (hCut (pairRoundingRelabel o σ) u)
      exact abs_le.mpr ⟨H.1.trans (le_max_left _ _),max_le H.2 H'.2⟩
    have H := rounding_stopped_noise_bound b hm F W ⟨by have := hW.1; omega,by have := hW.2; omega⟩
      hK' hG' hFitI hFitO σ β v s hs
    dsimp only at H
    have hN := rounding_product_prefix_expectation hk hl (G σ.1 σ.2)
    change (𝔼 o : ChainOrders b, (E o σ u)^2) ≤
      48*(𝔼 p : A, 𝔼 q : B, G σ.1 σ.2 (orderedPrefix p k) (orderedPrefix q l))+
        3*I₀ σ.1+3*O₀ σ.2 at H
    rwa [hN] at H
  let μ (π σ : ChainOrders b) := matchingLabelWeight p π.1 σ.1*matchingLabelWeight p π.2 σ.2
  let T (σ : ChainOrders b) := 48*N σ.1 σ.2+3*I₀ σ.1+3*O₀ σ.2
  have hμ (π σ : ChainOrders b) : 0 ≤ μ π σ :=
    mul_nonneg ((matching_label_weight_probability p hp π.1).1 σ.1)
      ((matching_label_weight_probability p hp π.2).1 σ.2)
  rw [pair_rounding_outcome_conditional f p (fun o _ σ u => (E o σ u)^2)]
  change (𝔼 π : ChainOrders b, ∑ σ : ChainOrders b, ∑ u, μ π σ*f.weight u*
    (𝔼 o : ChainOrders b, (E o σ u)^2)) ≤ _
  refine (expect_le_expect (g := fun π => ∑ σ : ChainOrders b, ∑ u, μ π σ*f.weight u*T σ)
    (fun π _ => sum_le_sum fun σ _ => sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (hB σ u) (mul_nonneg (hμ π σ) (hf.1 u)))).trans ?_
  have hTot (π σ : ChainOrders b) : (∑ u, μ π σ*f.weight u*T σ) = μ π σ*T σ := by
    rw [← sum_mul,← mul_sum,hf.2.1,mul_one]
  simp only [hTot]
  rw [← univ_product_univ,expect_product]
  have hExpand (π : A) (ρ : B) :
      (∑ σ ∈ (univ : Finset A) ×ˢ (univ : Finset B), μ (π,ρ) σ*T σ) =
      ∑ σ : A, ∑ τ : B, matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*
        (48*N σ τ+(3*I₀ σ+3*O₀ τ)) := by
    rw [sum_product]
    apply sum_congr rfl
    intro σ _
    apply sum_congr rfl
    intro τ _
    dsimp only [T,μ,Prod.fst,Prod.snd]
    ring
  have hSplit (π σ : A) (ρ τ : B) :
      matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*(48*N σ τ+(3*I₀ σ+3*O₀ τ)) =
      matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*(48*N σ τ)+
        matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*(3*I₀ σ+3*O₀ τ) :=
    mul_add _ _ _
  have hExp :
      (𝔼 π : A, 𝔼 ρ : B, ∑ σ ∈ (univ : Finset A) ×ˢ (univ : Finset B), μ (π,ρ) σ*T σ) =
      𝔼 π : A, 𝔼 ρ : B, ∑ σ : A, ∑ τ : B,
        matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*(48*N σ τ+(3*I₀ σ+3*O₀ τ)) := by
    exact expect_congr rfl (fun π _ => expect_congr rfl (fun ρ _ => hExpand π ρ))
  change (𝔼 π : A, 𝔼 ρ : B, ∑ σ ∈ (univ : Finset A) ×ˢ (univ : Finset B), μ (π,ρ) σ*T σ) ≤ _
  rw [hExp]
  simp only [hSplit,sum_add_distrib,expect_add_distrib]
  rw [matching_product_law_add p hp (fun _ σ => 3*I₀ σ) (fun _ τ => 3*O₀ τ)]
  have hDom (π : A) (ρ : B) (σ : A) (τ : B) :
      matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*(48*N σ τ) =
      48*(matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*N σ τ) := by ring
  have hDom₁ (π : A) (σ : A) :
      matchingLabelWeight p π σ*(3*I₀ σ) = 3*(matchingLabelWeight p π σ*I₀ σ) := by ring
  have hDom₂ (ρ : B) (τ : B) :
      matchingLabelWeight p ρ τ*(3*O₀ τ) = 3*(matchingLabelWeight p ρ τ*O₀ τ) := by ring
  simp only [hDom,hDom₁,hDom₂,← mul_sum,← mul_expect]
  have hNI := matching_joint_slice_dirichlet_law (k := k) (l := l)
    (show 2 ≤ b.m by omega) (show 2 ≤ b.N by omega) r p hp
  dsimp only at hNI
  rw [slice_point_product_expectation (fun V U => (r U V)^2),
    slice_point_product_expectation (fun V U => (hiddenExchangeSum (fun X => r X V) U)^2),
    slice_point_product_expectation (fun U V => (hiddenExchangeSum (r U) V)^2)] at hNI
  change (𝔼 π : A, 𝔼 ρ : B, ∑ σ : A, ∑ τ : B,
    matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*N σ τ) ≤
    2*(2*p/(b.m : ℝ)*D*I)+2*(2*p/(b.N : ℝ)*D*O) at hNI
  have hMI := expect_le_expect (s := (univ : Finset A)) (fun (π : A) _ => matching_order_linear_maximal_energy hW.1 hK d₁ p hp π)
  have hMO := expect_le_expect (s := (univ : Finset B)) (fun (ρ : B) _ => matching_order_linear_maximal_energy hW.2 hG d₂ p hp ρ)
  simp only [expect_const univ_nonempty] at hMI hMO
  have hMix := add_le_add (mul_le_mul_of_nonneg_left hNI (by norm_num : (0 : ℝ) ≤ 48))
    (add_le_add (mul_le_mul_of_nonneg_left hMI (by norm_num : (0 : ℝ) ≤ 3))
      (mul_le_mul_of_nonneg_left hMO (by norm_num : (0 : ℝ) ≤ 3)))
  simpa only [add_assoc,I₀,O₀,B₁,B₂] using hMix

end WindowRanks
