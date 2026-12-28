module

public import Joined.PrivateProjectionEnergy
public import Joined.RoundingFieldBoxVariation
public import Joined.RoundingLinearGrowthBound

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The terminal residual uses a normalization that makes the
terminal linear score condition to the original central score. -/
noncomputable def roundingTerminalResidual {a : Parameters} (b : Split a)
    (hm : b.m ≤ a.n) {J : Type*} [Fintype J] (F : J → HiddenField a)
    (W : ℕ) (β : ℝ) (c : Fin b.m → ℝ) (d : Fin b.N → ℝ)
    (U : Row b.m) (V : Row b.N) : ℝ :=
  (∑ j, (F j).value b (rankPairRow b hm (U,V)))-β-
    ((((b.m-b.K : ℕ) : ℝ)/((b.m-(b.K+W) : ℕ) : ℝ))*score c U+
      (((b.N-b.g : ℕ) : ℝ)/((b.N-(b.g+W) : ℕ) : ℝ))*score d V)

set_option maxHeartbeats 900000 in
/-- The terminal residual's squared norm is bounded by the central
approximation error and independent field and linear growth costs. -/
theorem rounding_terminal_residual_norm {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {J : Type*} [Fintype J] (F : J → HiddenField a)
    (W : ℕ) (R c : ℝ) (hc : 0 < c) (hR : (W : ℝ) ≤ R)
    (hK : 2 ≤ b.K) (hg : 2 ≤ b.g) (hW : W ≤ b.K ∧ W ≤ b.g)
    (hI : 2*(b.K+W) ≤ b.m) (hO : 2*(b.g+W) ≤ b.N)
    (hMargin : 2 ≤ c*(b.K : ℝ) ∧ 2 ≤ c*(b.g : ℝ))
    (hF : ∀ j X, |(F j).test X| ≤ 1)
    (hField : ∀ j (X : Row a.n),
      |(prefixCount b.m X : ℝ)-b.K| ≤ R →
      |((X.card-prefixCount b.m X : ℕ) : ℝ)-b.g| ≤ R →
      ((F j).conditionalRows b X).Nonempty ∧ HiddenFieldMode.rec (motive := fun _ => Prop)
        (c*(b.K : ℝ) ≤ ((F j).insideSize : ℝ)-prefixCount b.m X ∧
          c*(b.g : ℝ) ≤ ((F j).outsideSize : ℝ)-(X.card-prefixCount b.m X : ℕ))
        (c*(b.K : ℝ) ≤ (b.m : ℝ)-prefixCount b.m X-(F j).insideSize ∧
          c*(b.g : ℝ) ≤ (b.N : ℝ)-(X.card-prefixCount b.m X : ℕ)-(F j).outsideSize) (F j).mode)
    (β : ℝ) (v : Fin a.n → ℝ)
    (hv : CenteredOnParts b v) :
    let d₁ (x : Fin b.m) := v (rankPairInside b hm x)
    let d₂ (x : Fin b.N) := v (rankPairOutside b hm x)
    let term := roundingTerminalResidual b hm F W β d₁ d₂
    let e₀ := 𝔼 o : ChainOrders b,
      ((∑ j, (F j).value b ((chainOfOrders o).row 0))-β-score v ((chainOfOrders o).row 0))^2
    let E := ∑ j, (F j).deviation b
    let H := 2*((2*(W : ℝ))/(c*(b.K : ℝ))+(2*(W : ℝ))/(c*(b.g : ℝ)))
    (𝔼 o : ChainOrders b, (term (orderedPrefix o.1 (b.K+W)) (orderedPrefix o.2 (b.g+W)))^2) ≤
      4*(e₀+64*H*E^2+
        (4*(W : ℝ)/(b.m : ℝ))*(∑ x, (d₁ x)^2)+(4*(W : ℝ)/(b.N : ℝ))*(∑ x, (d₂ x)^2)) := by
  classical
  intro d₁ d₂ term e₀ E H
  let F₀ (o : ChainOrders b) := ∑ j, (F j).value b ((chainOfOrders o).row 0)
  let F₁ (o : ChainOrders b) := ∑ j, (F j).value b (rankPairRow b hm
    (orderedPrefix o.1 (b.K+W),orderedPrefix o.2 (b.g+W)))
  let A (o : ChainOrders b) := F₀ o-β-score v ((chainOfOrders o).row 0)
  let X (o : ChainOrders b) := F₁ o-F₀ o
  let Y (p : Equiv.Perm (Fin b.m)) :=
    (((b.m-b.K : ℕ) : ℝ)/((b.m-(b.K+W) : ℕ) : ℝ))*score d₁ (orderedPrefix p (b.K+W))-
      score d₁ (orderedPrefix p b.K)
  let Z (q : Equiv.Perm (Fin b.N)) :=
    (((b.N-b.g : ℕ) : ℝ)/((b.N-(b.g+W) : ℕ) : ℝ))*score d₂ (orderedPrefix q (b.g+W))-
      score d₂ (orderedPrefix q b.g)
  have hF₀ (o : ChainOrders b) : (chainOfOrders o).row 0 =
      rankPairRow b hm (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g) := by
    simpa only [Int.add_zero,Int.sub_zero,Int.toNat_natCast] using chain_row_as_rank_pair hm o 0
  have hD₁ : ∑ x, d₁ x = 0 := by
    have hMap : (univ : Row b.m).map (rankPairInside b hm) = initialSegment a.n b.m :=
      map_orderEmbOfFin_univ _ _
    simpa only [← hMap,sum_map,d₁] using hv.1
  have hD₂ : ∑ x, d₂ x = 0 := by
    have hMap : (univ : Row b.N).map (rankPairOutside b hm) = (initialSegment a.n b.m)ᶜ :=
      map_orderEmbOfFin_univ _ _
    simpa only [← hMap,sum_map,d₂] using hv.2
  have hR₂ (o : ChainOrders b) :
      term (orderedPrefix o.1 (b.K+W)) (orderedPrefix o.2 (b.g+W)) = A o+X o-Y o.1-Z o.2 := by
    unfold term roundingTerminalResidual A X Y Z F₁
    rw [hF₀,central_score_part_sum hm v]
    unfold d₁ d₂
    ring
  have hV : Real.sqrt (𝔼 o : ChainOrders b, (X o)^2) ≤ 8*Real.sqrt H*E := by
    have H' := rounding_field_box_variation b hm F W R c hc hR (by omega) (by omega) hW hI hO
      hMargin hF hField (fun _ => (b.K+W,b.g+W)) (fun _ => (b.K,b.g))
      (fun _ => by dsimp; omega) (fun _ => by dsimp; omega)
    simpa only [X,F₁,F₀,hF₀,H,E] using H'
  have hV' : (𝔼 o : ChainOrders b, (X o)^2) ≤ 64*H*E^2 := by
    have HQ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hV 2
    rwa [Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _),mul_pow,mul_pow,
      Real.sq_sqrt (by unfold H; positivity),show (8 : ℝ)^2 = 64 by norm_num] at HQ
  have hY : (𝔼 p : Equiv.Perm (Fin b.m), (Y p)^2) ≤ (4*(W : ℝ)/b.m)*(∑ x, (d₁ x)^2) := by
    simpa only [Nat.add_sub_cancel_left,Y] using
      rounding_linear_growth_bound (l := b.K+W) hK (by omega) (by omega) d₁ hD₁
  have hZ : (𝔼 q : Equiv.Perm (Fin b.N), (Z q)^2) ≤ (4*(W : ℝ)/b.N)*(∑ x, (d₂ x)^2) := by
    simpa only [Nat.add_sub_cancel_left,Z] using
      rounding_linear_growth_bound (l := b.g+W) hg (by omega) (by omega) d₂ hD₂
  have hProd (Y₀ : Equiv.Perm (Fin b.m) → ℝ) (Z₀ : Equiv.Perm (Fin b.N) → ℝ) :
      (𝔼 o : ChainOrders b, Y₀ o.1) = (𝔼 p, Y₀ p) ∧
      (𝔼 o : ChainOrders b, Z₀ o.2) = (𝔼 q, Z₀ q) := by
    constructor <;> rw [← univ_product_univ,expect_product]
    · simp only [expect_const univ_nonempty]
    · simp only [expect_const univ_nonempty]
  have hPt (o : ChainOrders b) :
      (A o+X o-Y o.1-Z o.2)^2 ≤ 4*((A o)^2+(X o)^2+(Y o.1)^2+(Z o.2)^2) := by
    nlinarith only [sq_nonneg (A o-X o),sq_nonneg (A o+Y o.1),sq_nonneg (A o+Z o.2),
      sq_nonneg (X o+Y o.1),sq_nonneg (X o+Z o.2),sq_nonneg (Y o.1-Z o.2)]
  simp only [hR₂]
  refine (expect_le_expect (fun o _ => hPt o)).trans ?_
  simp only [← mul_expect,expect_add_distrib,(hProd (fun p => (Y p)^2) (fun q => (Z q)^2)).1,
    (hProd (fun p => (Y p)^2) (fun q => (Z q)^2)).2]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (add_le_add (le_refl _) hV') hY) hZ) (by norm_num)

end WindowRanks
