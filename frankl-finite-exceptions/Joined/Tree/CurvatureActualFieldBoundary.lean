module

public import Joined.CentralAggregateFieldComparison
public import Joined.CentralPairCorrelationFactor
public import Joined.CentralPartnerFieldComparison
public import Joined.PairFirstStopApproximation

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 850000 in
/-- The central error in the first weighted residual has its
actual containing and avoiding fields. The two resizing errors
are bounded on the original conditional row law. -/
theorem curvature_actual_field_boundary :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
      (hK₀ : K₀ ≤ min b.K b.g) (hSize : b.K+b.g = a.d) (hL : L ≤ (M : ℤ))
      (w : Row b.m → Row b.N → ℝ) (W : ℝ) (hW : 0 ≤ W)
      (hw : ∀ U ∈ slice b.m b.K, ∀ V ∈ slice b.N b.g, |w U V| ≤ W),
    let A (U : Row b.m) (V : Row b.N) :=
      𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
        centralAggregateCoordinates f hm U V X Y
    let P (U : Row b.m) (V : Row b.N) := centralPartnerCutoffMean f U V
    let F (U : Row b.m) (V : Row b.N) := pairProjectionFieldValue f (rankPairRow b hm (U,V))
    |𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g, w U V*(F U V+P U V-A U V)| ≤
      W*C*(M : ℝ)^2/min b.K b.g := by
  obtain ⟨K₀,C,hC,hPartner⟩ := central_partner_field_comparison
  let H := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (3/4))^j
  have hH : 0 ≤ H := tsum_nonneg fun _ => by positivity
  refine ⟨K₀,24*H+2*C,by positivity,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀' hSize hL w W hW hw A P F
  let F' (U : Row b.m) (V : Row b.N) :=
    ∑ z ∈ Ioc (-2*(M : ℤ)) (2*(M : ℤ)),
      ((pairContainingField f z).value b (rankPairRow b hm (U,V))-(pairContainingField f z).center)
  let P' (U : Row b.m) (V : Row b.N) :=
    ∑ j ∈ Ioc (-(M : ℤ)) (M : ℤ),
      ((pairAvoidingField f j).value b (rankPairRow b hm (U,V))-(pairAvoidingField f j).center)
  let S := slice b.m b.K ×ˢ slice b.N b.g
  let X (UV : Row b.m × Row b.N) := A UV.1 UV.2-F' UV.1 UV.2
  let Y (UV : Row b.m × Row b.N) := P UV.1 UV.2-P' UV.1 UV.2
  let Wt (UV : Row b.m × Row b.N) := w UV.1 UV.2
  have hS : S.Nonempty := by
    dsimp only [S,Window.slice]
    exact (powersetCard_nonempty.mpr (by simp; omega)).product (powersetCard_nonempty.mpr (by simp; omega))
  have hX : Real.sqrt (𝔼 UV ∈ S, (X UV)^2) ≤ 24*H*(M : ℝ)^2/min b.K b.g := by
    rw [show S = slice b.m b.K ×ˢ slice b.N b.g from rfl,expect_product]
    exact central_aggregate_field_comparison f hf hm hKM hgM hKi hgi hSize hL
  have hY : Real.sqrt (𝔼 UV ∈ S, (Y UV)^2) ≤ 2*C*(M : ℝ)^2/min b.K b.g := by
    rw [show S = slice b.m b.K ×ˢ slice b.N b.g from rfl,expect_product]
    exact hPartner f hf hm hKM hgM hKi hgi hK₀'
  have hweight : (𝔼 UV ∈ S, (Wt UV)^2) ≤ W^2 := by
    calc
      _ ≤ 𝔼 _ ∈ S, W^2 := by
        refine expect_le_expect fun UV hUV => ?_
        obtain ⟨hI,hO⟩ := mem_product.mp hUV
        simpa only [Wt,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw UV.1 hI UV.2 hO) 2
      _ = _ := expect_const hS _
  have hb (G : Row b.m × Row b.N → ℝ) : |𝔼 UV ∈ S, Wt UV*G UV| ≤ W*Real.sqrt (𝔼 UV ∈ S, (G UV)^2) := by
    have hh := expect_mul_sq_le_sq_mul_sq S Wt G
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
    exact hh.trans (mul_le_mul_of_nonneg_right hweight (expect_nonneg fun _ _ => sq_nonneg _))
  have he : (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g, w U V*(F U V+P U V-A U V)) =
      (𝔼 UV ∈ S, Wt UV*Y UV)-(𝔼 UV ∈ S, Wt UV*X UV) := by
    rw [← expect_sub_distrib,show S = slice b.m b.K ×ˢ slice b.N b.g from rfl,expect_product]
    refine expect_congr rfl fun U _ => expect_congr rfl fun V _ => ?_
    dsimp only [F,pairProjectionFieldValue,X,Y,F',P',Wt]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add ((hb Y).trans (mul_le_mul_of_nonneg_left hY hW))
    ((hb X).trans (mul_le_mul_of_nonneg_left hX hW))).trans_eq ?_)
  ring

end WindowTree

namespace WindowTree

set_option maxHeartbeats 1000000 in
/-- The fixed central residual in the actual disjoint pair law. -/
theorem curvature_actual_central_pair_boundary :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
      (hK₀ : K₀ ≤ min b.K b.g) (hSize : b.K+b.g = a.d) (hL : L ≤ (M : ℤ))
      (w : Row a.n → ℝ) (W : ℝ) (hW : 0 ≤ W)
      (hw : ∀ U ∈ slice b.m b.K, ∀ V ∈ slice b.N b.g, |w (rankPairRow b hm (U,V))| ≤ W),
    let c (o : ChainOrders b) := (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g)
    let F (p : ChainOrders b) := pairProjectionFieldValue f ((chainOfOrders p).row 0)
    let B (p q : ChainOrders b) := centralAggregateCoordinates f hm (c p).1 (c p).2 (c q).1 (c q).2
    |centralPairMean f (fun o _ v => w ((chainOfOrders o.1).row 0)*(F o.1+(f.cutoff o.2 v : ℝ)-B o.1 o.2))| ≤
      W*C*(M : ℝ)^2/min b.K b.g := by
  obtain ⟨K₀,C,hC,h⟩ := curvature_actual_field_boundary
  refine ⟨K₀,C,hC,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀' hSize hL w W hW hw c F B
  let Wt (U : Row b.m) (V : Row b.N) := w (rankPairRow b hm (U,V))
  let A (U : Row b.m) (V : Row b.N) (X : Row b.m) (Y : Row b.N) :=
    pairProjectionFieldValue f (rankPairRow b hm (U,V))-centralAggregateCoordinates f hm U V X Y
  have hRow (o : ChainOrders b) : (chainOfOrders o).row 0 = rankPairRow b hm (c o) := by
    rw [chain_row_as_rank_pair hm]
    simp [c]
  have he := central_pair_first_correlation_factor f hf hm (by omega) (by omega)
    (fun p _ => w ((chainOfOrders p).row 0))
    (fun q v => -(f.cutoff q v : ℝ)) A
  dsimp only at he
  have hh (U : Row b.m) (V : Row b.N) (hU : U ∈ slice b.m b.K) (hV : V ∈ slice b.N b.g) :
      (𝔼 p ∈ centralOrderFiber b U V, ∑ u, f.weight u*w ((chainOfOrders p).row 0)) = Wt U V := by
    have hn := central_order_fiber_nonempty (by omega) (by omega) U V hU hV
    rw [expect_congr rfl (g := fun _ => Wt U V) ?_,expect_const hn]
    intro p hp
    obtain ⟨hP₁,hP₂⟩ := (mem_filter.mp hp).2
    rw [hRow,← sum_mul,hf.2.1,one_mul]
    simp only [Wt,c,hP₁,hP₂]
  have hleft : (centralPairMean f (fun o _ v =>
      w ((chainOfOrders o.1).row 0)*(F o.1+(f.cutoff o.2 v : ℝ)-B o.1 o.2))) =
      centralPairMean f (fun o _ v => w ((chainOfOrders o.1).row 0)*
        (A (c o.1).1 (c o.1).2 (c o.2).1 (c o.2).2 - -(f.cutoff o.2 v : ℝ))) := by
    apply congrArg (centralPairMean f)
    funext o u v
    simp only [F,B,A,hRow,Prod.mk.eta]
    ring
  rw [hleft,he]
  have hb := h f hf hm hKM hgM hKi hgi hK₀' hSize hL Wt W hW hw
  dsimp only at hb
  refine le_trans (b := _)
    (le_of_eq (congrArg abs ?_)) hb
  refine expect_congr rfl fun U hU => expect_congr rfl fun V hV => ?_
  rw [hh U V hU hV]
  apply congrArg (fun x : ℝ => Wt U V*x)
  have hUn : (Uᶜ.powersetCard b.K).Nonempty := by
    rw [powersetCard_nonempty,card_compl,Fintype.card_fin,(mem_powersetCard.mp hU).2]
    omega
  have hVn : (Vᶜ.powersetCard b.g).Nonempty := by
    rw [powersetCard_nonempty,card_compl,Fintype.card_fin,(mem_powersetCard.mp hV).2]
    omega
  have hNeg (X : Row b.m) (Y : Row b.N) :
      (𝔼 q ∈ centralOrderFiber b X Y, ∑ v, f.weight v * -(f.cutoff q v : ℝ)) =
        -(𝔼 q ∈ centralOrderFiber b X Y, ∑ v, f.weight v * (f.cutoff q v : ℝ)) := by
    rw [← expect_neg_distrib]
    refine expect_congr rfl fun q _ => ?_
    simp only [mul_neg,sum_neg_distrib]
  dsimp only [A,centralPartnerCutoffMean,Last.Lev.realExpect]
  simp only [hNeg,sub_neg_eq_add,expect_add_distrib,expect_sub_distrib,expect_const hVn,expect_const hUn]
  ring

end WindowTree
