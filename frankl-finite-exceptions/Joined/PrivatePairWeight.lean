module

public import Joined.CentralCutoffConditionalNorm
public import Joined.CutoffPairMomentComparison
public import Joined.PrivateIndependentPair
public import Joined.PrivateJointSurvival

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

local notation "CoinPair" f => Fin (PrivateRankTests.count f) × Fin (PrivateRankTests.count f)

open Classical in
/-- Explicit point weights for the product of private coins and any
finite law on pairs of orders. -/
noncomputable def privatePairWeight {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (S : Finset (ChainOrders b × ChainOrders b))
    (x : (ChainOrders b × ChainOrders b) × CoinPair f) : ℝ :=
  if x.1 ∈ S then (f.weight x.2.1*f.weight x.2.2)/S.card else 0

open Classical in
theorem private_pair_sum_as_weight {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (S : Finset (ChainOrders b × ChainOrders b))
    (F : (ChainOrders b × ChainOrders b) → Fin f.count → Fin f.count → ℝ) :
    (∑ x, privatePairWeight f S x*F x.1 x.2.1 x.2.2) =
      𝔼 o ∈ S, ∑ u, ∑ v, f.weight u*f.weight v*F o u v := by
  rw [← univ_product_univ,Finset.sum_product,expect_eq_sum_div_card,sum_div]
  have h (o : ChainOrders b × ChainOrders b) :
      (∑ y : CoinPair f, privatePairWeight f S (o,y)*F o y.1 y.2) =
        if o ∈ S then (∑ u, ∑ v, f.weight u*f.weight v*F o u v)/S.card else 0 := by
    by_cases ho : o ∈ S
    · simp only [ho,if_pos,privatePairWeight,Prod.fst,Prod.snd,sum_div]
      rw [← univ_product_univ,Finset.sum_product]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    · simp [privatePairWeight,ho]
  simp_rw [h]
  let g (o : ChainOrders b × ChainOrders b) :=
    (∑ u, ∑ v, f.weight u*f.weight v*F o u v)/(S.card : ℝ)
  have hg : (∑ o ∈ univ.filter (· ∈ S), g o) = ∑ o ∈ S, g o := by
    rw [filter_mem_eq_inter,univ_inter]
  refine Eq.trans ?_ ((sum_filter (s := univ) (p := fun o => o ∈ S) (f := g)).symm.trans hg)
  exact sum_congr rfl fun o _ => by by_cases ho : o ∈ S <;> simp [ho,g]

/-- The two square moments differ by twice the difference of their
joint survival sums over the full private clip. -/
theorem private_pair_square_survival_difference {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid)
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N) :
    let J := Icc (-(M : ℤ)) (M : ℤ)
    centralPairMean f (fun o u v => ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ))^2)-
      independentPrivatePairMean f (fun o u v => ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ))^2) =
    2*∑ p ∈ J ×ˢ J,
      ((𝔼 o ∈ centralDisjointOrders b, private_rank_mean f p.1 ((chainOfOrders o.1).row p.1)*
        private_rank_mean f p.2 ((chainOfOrders o.2).row p.2))-
        groupSurvival (privateGroupTests f) p.1*groupSurvival (privateGroupTests f) p.2) := by
  classical
  intro J
  let Ω := (ChainOrders b × ChainOrders b) × CoinPair f
  let w : Ω → ℝ := privatePairWeight f (centralDisjointOrders b)
  let v : Ω → ℝ := privatePairWeight f univ
  let X (o : Ω) := f.cutoff o.1.1 o.2.1
  let Y (o : Ω) := f.cutoff o.1.2 o.2.2
  have hBound (o : ChainOrders b) (u : Fin f.count) : f.cutoff o u ∈ Icc (-(M : ℤ)-1) (M : ℤ) := by
    have h := abs_le.mp (private_cutoff_abs_bound f hf o u)
    apply mem_Icc.mpr
    have h₁ : -(M : ℤ) ≤ f.cutoff o u := by exact_mod_cast h.1
    exact ⟨by omega,by exact_mod_cast h.2⟩
  have hCL (F : ChainOrders b → Fin f.count → ℝ) :
      (∑ o, w o*F o.1.1 o.2.1) = ∑ o, v o*F o.1.1 o.2.1 := by
    dsimp only [w,v]
    rw [private_pair_sum_as_weight f _ (fun o u _ => F o.1 u),
      private_pair_sum_as_weight f _ (fun o u _ => F o.1 u)]
    exact (central_pair_mean_first f hf hm hI hO F).trans (independent_private_pair_first f hf F).symm
  have hCR (F : ChainOrders b → Fin f.count → ℝ) :
      (∑ o, w o*F o.1.2 o.2.2) = ∑ o, v o*F o.1.2 o.2.2 := by
    dsimp only [w,v]
    rw [private_pair_sum_as_weight f _ (fun o _ v => F o.2 v),
      private_pair_sum_as_weight f _ (fun o _ v => F o.2 v)]
    exact ((central_pair_mean_swap f (fun o _ v => F o.2 v)).trans
      (central_pair_mean_first f hf hm hI hO F)).trans (independent_private_pair_second f hf F).symm
  have hMass : (∑ o, w o) = ∑ o, v o := by simpa only [mul_one] using hCL (fun _ _ => 1)
  have H := cutoff_pair_square_difference w v X Y X Y (-(M : ℤ)-1) (M : ℤ)
    (fun _ => hBound _ _) (fun _ => hBound _ _) (fun _ => hBound _ _) (fun _ => hBound _ _)
    hMass (hCL (fun o u => (f.cutoff o u : ℝ))) (hCR (fun o u => (f.cutoff o u : ℝ)))
    (hCL (fun o u => (f.cutoff o u : ℝ)^2)) (hCR (fun o u => (f.cutoff o u : ℝ)^2))
  dsimp only [w,v,X,Y] at H
  rw [private_pair_sum_as_weight f _ (fun o u v => ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ))^2),
    private_pair_sum_as_weight f _ (fun o u v => ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ))^2)] at H
  rw [show Ioc (-(M : ℤ)-1) (M : ℤ) = J by
    ext z
    simp only [J,mem_Icc,mem_Ioc]
    omega] at H
  refine H.trans (congrArg (fun t : ℝ => 2*t) (sum_congr rfl fun p hp => ?_))
  have hi := (mem_Icc.mp (mem_product.mp hp).1).1
  have hj := (mem_Icc.mp (mem_product.mp hp).2).1
  let T (o : ChainOrders b × ChainOrders b) (u v : Fin f.count) : ℝ :=
    if p.1 ≤ f.cutoff o.1 u ∧ p.2 ≤ f.cutoff o.2 v then 1 else 0
  rw [private_pair_sum_as_weight f _ T,private_pair_sum_as_weight f _ T,
    expect_congr rfl (fun o _ => private_joint_survival_product f hf p.1 p.2 hi hj o.1 o.2)]
  congr 1
  change independentPrivatePairMean f T = _
  let U (o : ChainOrders b) (u : Fin f.count) : ℝ := if p.1 ≤ f.cutoff o u then 1 else 0
  let V (o : ChainOrders b) (u : Fin f.count) : ℝ := if p.2 ≤ f.cutoff o u then 1 else 0
  have hT : T = fun o u v => U o.1 u*V o.2 v := by
    funext o u v
    simp only [T,U,V]
    split_ifs <;> simp_all
  rw [hT,independent_private_pair_multiply]
  simp only [groupSurvival,private_group_mean_eq _ hf hm]
  rfl

end WindowRanks
