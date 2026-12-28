module

public import Joined.CentralCutoffConditionalNorm
public import Joined.FirstStopSampleMoment
public import Joined.LinearPrefixTower
public import Joined.PairCutoffLaws

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem private_average_add {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (G H : ChainOrders b → Fin f.count → ℝ) :
    f.average (fun o u => G o u+H o u) = f.average G+f.average H := by
  unfold PrivateRankTests.average Window.expectation
  simp only [mul_add,sum_add_distrib,add_div]

private theorem private_average_mul {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (s : ℝ) (G : ChainOrders b → Fin f.count → ℝ) :
    f.average (fun o u => s*G o u) = s*f.average G := by
  unfold PrivateRankTests.average Window.expectation
  simp only [mul_left_comm (f.weight _) s,← mul_sum,mul_div_assoc]

private theorem private_average_nonneg {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (G : ChainOrders b → Fin f.count → ℝ)
    (hG : ∀ o u, 0 ≤ G o u) : 0 ≤ f.average G :=
  div_nonneg (sum_nonneg fun o _ => sum_nonneg fun u _ => mul_nonneg (hf.1 u) (hG o u)) (by positivity)

/-- Projection onto the centered linear score and constants bounds
the second moment of the linear part by the cutoff second moment. -/
theorem private_projected_score_square_le {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (μ : ℝ) (c : Fin a.n → ℝ)
    (hP : f.Projected μ c) (hMean : f.average (fun o _ => score c ((chainOfOrders o).row 0)) = 0) :
    f.average (fun o _ => (score c ((chainOfOrders o).row 0))^2) ≤
      f.average (fun o u => (f.cutoff o u : ℝ)^2) := by
  let Z (o : ChainOrders b) := score c ((chainOfOrders o).row 0)
  let X (o : ChainOrders b) (u : Fin f.count) := (f.cutoff o u : ℝ)
  let R (o : ChainOrders b) (u : Fin f.count) := X o u-μ-Z o
  have hO : f.average (fun o u => R o u*Z o) = 0 := hP.2.2 c hP.1
  have hM : f.average (fun o _ => Z o) = 0 := hMean
  have hEq (o : ChainOrders b) (u : Fin f.count) :
      (X o u)^2 = (Z o)^2+(X o u-Z o)^2+2*((R o u*Z o)+μ*Z o) := by
    unfold R
    ring
  change f.average (fun o _ => (Z o)^2) ≤ f.average (fun o u => (X o u)^2)
  simp only [hEq,private_average_add,private_average_mul,hO,hM,mul_zero,add_zero]
  exact le_add_of_nonneg_right (private_average_nonneg f hf _ (fun _ _ => sq_nonneg _))

private theorem private_average_order_only {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (G : ChainOrders b → ℝ) :
    f.average (fun o _ => G o) = 𝔼 o : ChainOrders b, G o := by
  unfold PrivateRankTests.average Window.expectation
  simp only [← expect_eq_sum_div_card,← sum_mul,hf.2.1,one_mul]

theorem central_score_part_sum {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (U : Row b.m) (V : Row b.N) :
    score c (rankPairRow b hm (U,V)) =
      score (fun x => c (rankPairInside b hm x)) U+
        score (fun x => c (rankPairOutside b hm x)) V := by
  have hD : Disjoint (U.map (rankPairInside b hm)) (V.map (rankPairOutside b hm)) := by
    apply disjoint_compl_right.mono
    · intro x hx
      obtain ⟨z,_,rfl⟩ := mem_map.mp hx
      exact orderEmbOfFin_mem _ _ _
    · intro x hx
      obtain ⟨z,_,rfl⟩ := mem_map.mp hx
      exact orderEmbOfFin_mem _ _ _
  simp only [score,rankPairRow,Prod.fst,Prod.snd,sum_union hD,sum_map]

/-- The central score has mean zero and exact second moment on the
independent pair of central slices. -/
theorem private_central_score_moments {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hK : 2 ≤ b.K) (hg : 2 ≤ b.g) (hI : b.K ≤ b.m) (hO : b.g ≤ b.N)
    (c : Fin a.n → ℝ) (hc : CenteredOnParts b c) :
    let t (k n : ℕ) : ℝ := ((k : ℝ)/n)*(1-((k : ℝ)-1)/((n : ℝ)-1))
    f.average (fun o _ => score c ((chainOfOrders o).row 0)) = 0 ∧
      f.average (fun o _ => (score c ((chainOfOrders o).row 0))^2) =
        t b.K b.m*(∑ x ∈ initialSegment a.n b.m, (c x)^2)+
        t b.g b.N*(∑ x ∈ (initialSegment a.n b.m)ᶜ, (c x)^2) := by
  intro t
  let I := initialSegment a.n b.m
  let C (x : Fin b.m) := c (rankPairInside b hm x)
  let D (y : Fin b.N) := c (rankPairOutside b hm y)
  have hMapI : (univ : Row b.m).map (rankPairInside b hm) = I := map_orderEmbOfFin_univ _ _
  have hMapO : (univ : Row b.N).map (rankPairOutside b hm) = Iᶜ := map_orderEmbOfFin_univ _ _
  have hCI : ∑ x, C x = 0 := by
    have H := hc.1
    change (∑ x ∈ I, c x) = 0 at H
    rw [← hMapI,sum_map] at H
    exact H
  have hCO : ∑ x, D x = 0 := by
    have H := hc.2
    change (∑ x ∈ Iᶜ, c x) = 0 at H
    rw [← hMapO,sum_map] at H
    exact H
  have hMeanI : (𝔼 U ∈ slice b.m b.K, score C U) = 0 := by
    rw [show (slice b.m b.K) = (univ : Row b.m).powersetCard b.K from rfl,
      uniform_subset_score_mean _ (by simpa using hI),score,hCI,mul_zero]
  have hMeanO : (𝔼 V ∈ slice b.N b.g, score D V) = 0 := by
    rw [show (slice b.N b.g) = (univ : Row b.N).powersetCard b.g from rfl,
      uniform_subset_score_mean _ (by simpa using hO),score,hCO,mul_zero]
  have hG (H : ℝ → ℝ) :
      f.average (fun o _ => H (score c ((chainOfOrders o).row 0))) =
        𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g, H (score C U+score D V) := by
    rw [private_average_order_only f hf]
    simp only [chain_row_as_rank_pair hm,Int.add_zero,Int.sub_zero,Int.toNat_natCast,
      central_score_part_sum hm c]
    rw [← univ_product_univ,expect_product]
    change (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
      H (score C (orderedPrefix p b.K)+score D (orderedPrefix q b.g))) = _
    have hOut (p : Equiv.Perm (Fin b.m)) := uniform_order_prefix hO
      (fun V => H (score C (orderedPrefix p b.K)+score D V))
    simp only [hOut]
    exact uniform_order_prefix hI (fun U => 𝔼 V ∈ slice b.N b.g, H (score C U+score D V))
  have hU : (slice b.m b.K).Nonempty := powersetCard_nonempty.mpr (by simpa using hI)
  have hV : (slice b.N b.g).Nonempty := powersetCard_nonempty.mpr (by simpa using hO)
  constructor
  · change f.average (fun o _ => id (score c ((chainOfOrders o).row 0))) = 0
    rw [hG id]
    simp only [id_eq,expect_add_distrib,expect_const hV,expect_const hU,hMeanI,hMeanO,add_zero]
  · rw [hG (fun x => x^2)]
    simp only [add_sq,expect_add_distrib,← mul_expect,expect_const hV,expect_const hU,hMeanO,mul_zero,add_zero]
    have H₁ := slice_centered_sum_square_mean hK hI C hCI
    have H₂ := slice_centered_sum_square_mean hg hO D hCO
    change (𝔼 U ∈ slice b.m b.K, (score C U)^2) = t b.K b.m*(∑ x, (C x)^2) at H₁
    change (𝔼 V ∈ slice b.N b.g, (score D V)^2) = t b.g b.N*(∑ x, (D x)^2) at H₂
    change _ = t b.K b.m*(∑ x ∈ I, (c x)^2)+t b.g b.N*(∑ x ∈ Iᶜ, (c x)^2)
    rw [H₁,H₂]
    have hS₁ : (∑ x ∈ I, (c x)^2) = ∑ x, (C x)^2 := by
      rw [← hMapI,sum_map]
    have hS₂ : (∑ x ∈ Iᶜ, (c x)^2) = ∑ x, (D x)^2 := by
      rw [← hMapO,sum_map]
    rw [hS₁,hS₂]

end WindowRanks
