module

public import Joined.MatchingOrderEnergyBounds
public import Joined.PairRoundingProductLaw
public import Joined.PrivateProjectionEnergy

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The central linear change in the actual coupled experiment has
a second moment bounded by the two sampling fractions. -/
theorem pair_rounding_central_energy {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hK : 2 ≤ b.K) (hG : 2 ≤ b.g) (hk : b.K ≤ b.m) (hg : b.g ≤ b.N)
    (v : Fin a.n → ℝ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    let Z (o : ChainOrders b) := score v ((chainOfOrders o).row 0)
    let d₁ (x : Fin b.m) := v (rankPairInside b hm x)
    let d₂ (x : Fin b.N) := v (rankPairOutside b hm x)
    (∑ x : PairRoundingOutcome b f.count, pairRoundingOutcomeWeight f p x*
      (Z (pairRoundingRelabel x.1 x.2.2.1)-Z x.1)^2) ≤
      2*(((b.K : ℝ)/b.m)*(4*p*(∑ x, (d₁ x)^2)))+
      2*(((b.g : ℝ)/b.N)*(4*p*(∑ x, (d₂ x)^2))) := by
  classical
  intro Z d₁ d₂
  let A := Equiv.Perm (Fin b.m)
  let B := Equiv.Perm (Fin b.N)
  let X (o σ : A) := score (fun x => d₁ (σ x)-d₁ x) (orderedPrefix o b.K)
  let Y (o σ : B) := score (fun x => d₂ (σ x)-d₂ x) (orderedPrefix o b.g)
  have hScore {n : ℕ} (d : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (U : Row n) :
      score d (U.map π.toEmbedding)-score d U = score (fun x => d (π x)-d x) U := by
    simp only [score,sum_map,Equiv.toEmbedding_apply,sum_sub_distrib]
  have hZ (o σ : ChainOrders b) : Z (pairRoundingRelabel o σ)-Z o = X o.1 σ.1+Y o.2 σ.2 := by
    unfold Z X Y
    rw [chain_row_as_rank_pair hm,chain_row_as_rank_pair hm]
    simp only [Int.add_zero,Int.sub_zero,Int.toNat_natCast]
    rw [central_score_part_sum hm v,central_score_part_sum hm v,← hScore d₁ σ.1,← hScore d₂ σ.2]
    simp only [pairRoundingRelabel,ordered_prefix_relabel,d₁,d₂]
    ring
  simp only [hZ]
  rw [pair_rounding_product_law f hf p (fun o _ σ => (X o.1 σ.1+Y o.2 σ.2)^2)]
  dsimp only
  let I (σ : A) := 𝔼 o : A, (X o σ)^2
  let J (τ : B) := 𝔼 q : B, (Y q τ)^2
  have hP (σ : A) (τ : B) : (𝔼 o : A, 𝔼 q : B, (X o σ+Y q τ)^2) ≤ 2*I σ+2*J τ := by
    have hPt (o : A) (q : B) : (X o σ+Y q τ)^2 ≤ 2*(X o σ)^2+2*(Y q τ)^2 := by
      nlinarith only [sq_nonneg (X o σ-Y q τ)]
    exact (expect_le_expect (fun o _ => expect_le_expect (fun q _ => hPt o q))).trans_eq
      (by simp only [expect_add_distrib,← mul_expect,expect_const univ_nonempty,I,J])
  have hW (π σ : A) (ρ τ : B) : 0 ≤ matchingLabelWeight p π σ*matchingLabelWeight p ρ τ :=
    mul_nonneg ((matching_label_weight_probability p hp π).1 σ)
      ((matching_label_weight_probability p hp ρ).1 τ)
  refine (expect_le_expect (fun π _ => expect_le_expect (fun ρ _ =>
    sum_le_sum fun σ _ => sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hP σ τ) (hW π σ ρ τ)))).trans ?_
  rw [matching_product_law_add p hp (fun _ σ => 2*I σ) (fun _ τ => 2*J τ)]
  have hA (π σ : A) : matchingLabelWeight p π σ*(2*I σ) = 2*(matchingLabelWeight p π σ*I σ) := by ring
  have hB (ρ τ : B) : matchingLabelWeight p ρ τ*(2*J τ) = 2*(matchingLabelWeight p ρ τ*J τ) := by ring
  simp only [hA,hB,← mul_sum,← mul_expect]
  have hi := expect_le_expect (s := (univ : Finset A)) (fun (π : A) _ => matching_order_linear_energy hK hk d₁ p hp π)
  have hj := expect_le_expect (s := (univ : Finset B)) (fun (ρ : B) _ => matching_order_linear_energy hG hg d₂ p hp ρ)
  simp only [expect_const univ_nonempty] at hi hj
  exact add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num))
    (mul_le_mul_of_nonneg_left hj (by norm_num))

end WindowRanks
