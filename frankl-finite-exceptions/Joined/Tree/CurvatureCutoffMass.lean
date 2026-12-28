module

public import Joined.CentralAggregateMoments
public import Joined.CentralPairMarginalLaw
public import Joined.Tree.CurvatureRankFourier

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- The actual private cutoff measure in finite counting form. -/
noncomputable def curvatureCutoffMass {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (x : ChainOrders b × Fin f.count) : ℝ :=
  (Fintype.card (ChainOrders b) : ℝ)⁻¹*f.weight x.2

/-- The actual disjoint central pair with both private coins,
as a finite weighted probability. -/
noncomputable def curvatureCutoffPairMass {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L)
    (x : (ChainOrders b × ChainOrders b) × Fin f.count × Fin f.count) : ℝ :=
  finiteCountingMass (centralDisjointOrders b) x.1*f.weight x.2.1*f.weight x.2.2

theorem curvature_cutoff_mass_law {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (F : ChainOrders b → Fin f.count → ℝ) :
    (∑ x : ChainOrders b × Fin f.count, curvatureCutoffMass f x*F x.1 x.2) = f.average F := by
  simp only [curvatureCutoffMass,Fintype.sum_prod_type,PrivateRankTests.average,Window.expectation,card_univ]
  simp only [mul_assoc,← mul_sum,div_eq_inv_mul]

theorem curvature_cutoff_pair_mass_law {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L)
    (F : (ChainOrders b × ChainOrders b) → Fin f.count → Fin f.count → ℝ) :
    (∑ x : (ChainOrders b × ChainOrders b) × Fin f.count × Fin f.count,
      curvatureCutoffPairMass f x*F x.1 x.2.1 x.2.2) = centralPairMean f F := by
  rw [Fintype.sum_prod_type]
  have h (o : ChainOrders b × ChainOrders b) :
      (∑ y : Fin f.count × Fin f.count, curvatureCutoffPairMass f (o,y)*F o y.1 y.2) =
        finiteCountingMass (centralDisjointOrders b) o*(∑ u, ∑ v, f.weight u*f.weight v*F o u v) := by
    rw [Fintype.sum_prod_type]
    simp only [curvatureCutoffPairMass,mul_assoc,← mul_sum]
  simp only [h,finite_counting_mass_sum,centralPairMean,Last.Lev.realExpect]

theorem curvature_cutoff_mass_normalized {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) :
    (∀ x, 0 ≤ curvatureCutoffMass f x) ∧ (∑ x,curvatureCutoffMass f x) = 1 := by
  refine ⟨fun x => mul_nonneg (by positivity) (hf.1 x.2),?_⟩
  have hn : (Fintype.card (ChainOrders b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [mul_one,PrivateRankTests.average,Window.expectation,card_univ,hf.2.1,sum_const,
    nsmul_eq_mul,mul_one,div_self hn] using curvature_cutoff_mass_law f (fun _ _ => 1)

theorem curvature_cutoff_pair_mass_normalized {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid)
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N) :
    (∀ x, 0 ≤ curvatureCutoffPairMass f x) ∧ (∑ x,curvatureCutoffPairMass f x) = 1 := by
  refine ⟨fun x => ?_,?_⟩
  · unfold curvatureCutoffPairMass finiteCountingMass
    exact mul_nonneg (mul_nonneg (by split_ifs <;> positivity) (hf.1 x.2.1)) (hf.1 x.2.2)
  · have h := curvature_cutoff_pair_mass_law f (fun _ _ _ => 1)
    simp only [mul_one,centralPairMean,Last.Lev.realExpect,← mul_sum,hf.2.1] at h
    rw [h,central_pair_first_order_marginal hm hI hO (fun _ => 1),Fintype.expect_const]

theorem curvature_pair_score_first_moment {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (F : ChainOrders b → Fin f.count → ℝ) :
    centralPairMean f (fun o u _ => F o.1 u) = f.average F := by
  unfold centralPairMean PrivateRankTests.average Window.expectation Last.Lev.realExpect
  rw [← expect_eq_sum_div_card]
  have h (o : ChainOrders b × ChainOrders b) (u : Fin f.count) :
      (∑ v, f.weight u*f.weight v*F o.1 u) = f.weight u*F o.1 u := by
    simp only [mul_right_comm (f.weight u),← mul_sum,hf.2.1,mul_one]
  simp only [h]
  exact central_pair_first_order_marginal hm hI hO (fun p => ∑ u, f.weight u*F p u)

/-- The projected cutoff and pair-residual second moments from
the printed split-projection bound apply to these exact masses. -/
theorem curvature_cutoff_pair_residual_energy {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) :
    (∑ x,curvatureCutoffPairMass f x*
      ((f.cutoff x.1.1 x.2.1 : ℝ)+(f.cutoff x.1.2 x.2.2 : ℝ)-centralAggregateMean f x.1)^2) ≤
      pairAggregateError f := by
  rw [curvature_cutoff_pair_mass_law f
    (fun o u v => ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ)-centralAggregateMean f o)^2)]
  unfold pairAggregateError centralPairMean Window.expectation Last.Lev.realExpect centralAggregateMean
  rw [← expect_eq_sum_div_card]
  exact expect_le_expect fun o _ => le_add_of_nonneg_right
    (sum_nonneg fun z _ => div_nonneg (sum_nonneg fun A _ => sq_nonneg _) (by positivity))

end WindowTree
