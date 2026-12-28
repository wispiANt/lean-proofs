module

public import Joined.CentralCutoffConditionalNorm
public import Joined.PrefixConditionalProjection
public import Joined.Tree.CurvatureActualAggregateWeight
public import Joined.Tree.CurvatureActualScoreBudget
public import Joined.Tree.CurvatureProductCoefficient

@[expose] public section

open Finset Window WindowRanks LastTools
open scoped BigOperators

namespace WindowTree

private theorem curvature_extend_part {m n N : ℕ} (e : Fin m ↪ Fin n) (d : Fin N ↪ Fin n)
    (hD : ∀ x y, e x ≠ d y) (v : Fin m → ℝ) :
    ∃ w : Fin n → ℝ, (∀ x, w (e x) = v x) ∧ (∀ y, w (d y) = 0) := by
  classical
  exact ⟨Function.extend e v (fun _ => 0), e.injective.extend_apply _ _, fun y =>
    Function.extend_apply' v (fun _ => 0) (d y) (fun ⟨x,h⟩ => hD x y h)⟩

/-- Each coefficient of the actual projection is bounded by twice
the maximum absolute cutoff, on either part of the central row. -/
theorem curvature_actual_coefficient_bound {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hK : 0 < b.K) (hg : 0 < b.g) (hI : b.K < b.m) (hO : b.g < b.N)
    (m : ℝ) (c : Fin a.n → ℝ) (hp : f.Projected m c) :
    ∀ x, |c x| ≤ 2*M := by
  classical
  let I := initialSegment a.n b.m
  let e := rankPairInside b hm
  let d := rankPairOutside b hm
  let C (j : Fin b.m) := c (e j)
  let D (j : Fin b.N) := c (d j)
  have he : univ.map e = I := map_orderEmbOfFin_univ _ _
  have hd : univ.map d = Iᶜ := map_orderEmbOfFin_univ _ _
  have he_mem (x : Fin b.m) : e x ∈ I := by rw [← he]; exact mem_map.mpr ⟨x,mem_univ _,rfl⟩
  have hd_mem (y : Fin b.N) : d y ∈ Iᶜ := by rw [← hd]; exact mem_map.mpr ⟨y,mem_univ _,rfl⟩
  have hDisj (x : Fin b.m) (y : Fin b.N) : e x ≠ d y := by
    intro h
    exact (mem_compl.mp (hd_mem y)) (h ▸ he_mem x)
  have hc := hp.1.1
  have hD := hp.1.2
  change (∑ j ∈ I,c j) = 0 at hc
  change (∑ j ∈ Iᶜ,c j) = 0 at hD
  rw [← he,sum_map] at hc
  rw [← hd,sum_map] at hD
  let T (U : Row b.m) (V : Row b.N) :=
    𝔼 o ∈ centralOrderFiber b U V, ∑ u, f.weight u*(f.cutoff o u : ℝ)
  have hT (U : Row b.m) (_ : U ∈ slice b.m b.K) (V : Row b.N) (_ : V ∈ slice b.N b.g) : |T U V| ≤ M :=
    private_cutoff_conditional_abs_bound f hf _
  have hProj (w : Fin a.n → ℝ) (hw : CenteredOnParts b w) :
      (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
        (T U V-m-score c (rankPairRow b hm (U,V)))*score w (rankPairRow b hm (U,V))) = 0 := by
    have hh := hp.2.2 w hw
    unfold PrivateRankTests.average Window.expectation at hh
    rw [← expect_eq_sum_div_card,central_row_conditioned_mean hI.le hO.le] at hh
    rw [← hh]
    refine expect_congr rfl fun U hU => expect_congr rfl fun V hV => ?_
    let S := centralOrderFiber b U V
    have hS : S.Nonempty := central_order_fiber_nonempty hI.le hO.le U V hU hV
    have hr (o : ChainOrders b) (ho : o ∈ S) :
        (chainOfOrders o).row 0 = rankPairRow b hm (U,V) := by
      have h := (mem_filter.mp ho).2
      simp only [chain_row_as_rank_pair hm,Int.add_zero,Int.sub_zero,Int.toNat_natCast,h.1,h.2]
    change _ = 𝔼 o ∈ S, ∑ u, f.weight u*
      (((f.cutoff o u : ℝ)-m-score c ((chainOfOrders o).row 0))*score w ((chainOfOrders o).row 0))
    rw [expect_congr rfl (fun o ho => by rw [hr o ho])]
    have hc₁ (o : ChainOrders b) : (∑ u, f.weight u*
        (((f.cutoff o u : ℝ)-m-score c (rankPairRow b hm (U,V)))*score w (rankPairRow b hm (U,V)))) =
        ((∑ u, f.weight u*(f.cutoff o u : ℝ))-m-score c (rankPairRow b hm (U,V)))*
          score w (rankPairRow b hm (U,V)) := by
      simp only [← mul_assoc,← sum_mul]
      congr 1
      have hw₁ (x : ℝ) : (∑ u, f.weight u*x) = x := by rw [← sum_mul,hf.2.1,one_mul]
      simp only [mul_sub,sum_sub_distrib,hw₁]
    simp only [hc₁,← expect_mul,expect_sub_distrib,expect_const hS,T]
    rfl
  have hInside (v : Fin b.m → ℝ) (hv : ∑ j,v j = 0) :=
    curvature_extend_part e d hDisj v
  have hOutside (v : Fin b.N → ℝ) (hv : ∑ j,v j = 0) :=
    curvature_extend_part d e (fun y x h => hDisj x y h.symm) v
  have hIc (v : Fin b.m → ℝ) (hv : ∑ j,v j = 0) :
      (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
        (T U V-m-(∑ j ∈ U,C j)-(∑ j ∈ V,D j))*(∑ j ∈ U,v j)) = 0 := by
    obtain ⟨w,hwE,hwD⟩ := hInside v hv
    have hw : CenteredOnParts b w := by
      change (∑ j ∈ I,w j) = 0 ∧ (∑ j ∈ Iᶜ,w j) = 0
      constructor
      · rw [← he,sum_map]; simp only [hwE,hv,sum_const_zero]
      · rw [← hd,sum_map]; simp only [hwD,hv,sum_const_zero]
    have H := hProj w hw
    simp only [curvature_score_rank_pair,← show rankPairInside b hm = e from rfl,
      ← show rankPairOutside b hm = d from rfl] at H
    simp only [show rankPairInside b hm = e from rfl,show rankPairOutside b hm = d from rfl,
      hwE,hwD,sum_const_zero,add_zero,sub_add_eq_sub_sub,C,D] at H ⊢
    exact H
  have hOc (v : Fin b.N → ℝ) (hv : ∑ j,v j = 0) :
      (𝔼 V ∈ slice b.N b.g, 𝔼 U ∈ slice b.m b.K,
        (T U V-m-(∑ j ∈ V,D j)-(∑ j ∈ U,C j))*(∑ j ∈ V,v j)) = 0 := by
    obtain ⟨w,hwD,hwE⟩ := hOutside v hv
    have hw : CenteredOnParts b w := by
      change (∑ j ∈ I,w j) = 0 ∧ (∑ j ∈ Iᶜ,w j) = 0
      constructor
      · rw [← he,sum_map]; simp only [hwE,hv,sum_const_zero]
      · rw [← hd,sum_map]; simp only [hwD,hv,sum_const_zero]
    have H := hProj w hw
    rw [expect_comm]
    refine (expect_congr rfl fun U _ => expect_congr rfl fun V _ => ?_).trans H
    simp only [curvature_score_rank_pair,show rankPairInside b hm = e from rfl,
      show rankPairOutside b hm = d from rfl,hwE,hwD,C,D,sum_const_zero,zero_add]
    ring
  have h₁ := curvature_product_coefficient_bound hK hI hO.le T C D hc hD m M (Nat.cast_nonneg _) hT hIc
  have h₂ := curvature_product_coefficient_bound hg hO hI.le (fun V U => T U V) D C hD hc m M
    (Nat.cast_nonneg _) (fun V hV U hU => hT U hU V hV) hOc
  intro x
  by_cases hx : x ∈ I
  · rw [← he] at hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact h₁ j
  · have h' := mem_compl.mpr hx
    rw [← hd] at h'
    obtain ⟨j,_,rfl⟩ := mem_map.mp h'
    exact h₂ j

end WindowTree
