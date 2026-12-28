module

public import Joined.BoundedFieldDrift
public import Joined.ConditionalAggregateResize
public import Joined.PairProjectionFields
public import Joined.PrivateCutoffRankSum

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Conditional mean of the second private cutoff at a fixed first
central row, with independent completions of the second row. -/
noncomputable def centralPartnerCutoffMean {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (U : Row b.m) (V : Row b.N) : ℝ :=
  Last.Lev.realExpect (Uᶜ.powersetCard b.K) (fun X =>
    Last.Lev.realExpect (Vᶜ.powersetCard b.g) (fun Y =>
      Last.Lev.realExpect (centralOrderFiber b X Y) (fun o =>
        ∑ u, f.weight u*(f.cutoff o u : ℝ))))

/-- Conditional mean of one private rank test of the second row,
given the first central row. -/
noncomputable def centralPartnerRankMean {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (j : ℤ) (U : Row b.m) (V : Row b.N) : ℝ :=
  Last.Lev.realExpect (Uᶜ.powersetCard b.K) (fun X =>
    Last.Lev.realExpect (Vᶜ.powersetCard b.g) (fun Y =>
      Last.Lev.realExpect (centralOrderFiber b X Y) (fun o =>
        private_rank_mean f j ((chainOfOrders o).row j))))

/-- The partner cutoff mean is its centered passing sum on actual
rank continuations of the disjoint central row. -/
theorem central_partner_cutoff_rank_sum {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid)
    (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (U : Row b.m) (V : Row b.N) (hU : U.card = b.K) (hV : V.card = b.g) :
    centralPartnerCutoffMean f U V =
      ∑ j ∈ Ioc (-(M : ℤ)) (M : ℤ),
        (centralPartnerRankMean f j U V-(if j ≤ 0 then 1 else 0)) := by
  have hU' : (Uᶜ.powersetCard b.K).Nonempty := by
    rw [powersetCard_nonempty,card_compl,Fintype.card_fin,hU]
    omega
  have hV' : (Vᶜ.powersetCard b.g).Nonempty := by
    rw [powersetCard_nonempty,card_compl,Fintype.card_fin,hV]
    omega
  change (𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
    𝔼 o ∈ centralOrderFiber b X Y, ∑ u, f.weight u*(f.cutoff o u : ℝ)) = _
  simp only [private_cutoff_rank_mean f hf,expect_sum_comm]
  apply sum_congr rfl
  intro j _
  let I := if j ≤ 0 then (1 : ℝ) else 0
  change (𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
    𝔼 o ∈ centralOrderFiber b X Y, (private_rank_mean f j ((chainOfOrders o).row j)-I)) =
    centralPartnerRankMean f j U V-I
  have hFiber (X : Row b.m) (hX : X ∈ Uᶜ.powersetCard b.K)
      (Y : Row b.N) (hY : Y ∈ Vᶜ.powersetCard b.g) :
      (centralOrderFiber b X Y).Nonempty :=
    central_order_fiber_nonempty (by omega) (by omega) X Y
      (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hX).2⟩)
      (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hY).2⟩)
  have he (X : Row b.m) (hX : X ∈ Uᶜ.powersetCard b.K) :
      (𝔼 Y ∈ Vᶜ.powersetCard b.g, 𝔼 o ∈ centralOrderFiber b X Y,
        (private_rank_mean f j ((chainOfOrders o).row j)-I)) =
          (𝔼 Y ∈ Vᶜ.powersetCard b.g, 𝔼 o ∈ centralOrderFiber b X Y,
            private_rank_mean f j ((chainOfOrders o).row j))-I := by
    have hPoint (Y : Row b.N) (hY : Y ∈ Vᶜ.powersetCard b.g) :
        (𝔼 o ∈ centralOrderFiber b X Y, (private_rank_mean f j ((chainOfOrders o).row j)-I)) =
          (𝔼 o ∈ centralOrderFiber b X Y, private_rank_mean f j ((chainOfOrders o).row j))-I := by
      rw [expect_sub_distrib,expect_const (hFiber X hX Y hY)]
    calc
      _ = 𝔼 Y ∈ Vᶜ.powersetCard b.g, ((𝔼 o ∈ centralOrderFiber b X Y,
        private_rank_mean f j ((chainOfOrders o).row j))-I) := expect_congr rfl hPoint
      _ = _ := by rw [expect_sub_distrib,expect_const hV']
  calc
    _ = 𝔼 X ∈ Uᶜ.powersetCard b.K, ((𝔼 Y ∈ Vᶜ.powersetCard b.g,
      𝔼 o ∈ centralOrderFiber b X Y, private_rank_mean f j ((chainOfOrders o).row j))-I) :=
        expect_congr rfl he
    _ = _ := by rw [expect_sub_distrib,expect_const hU']; rfl

end WindowRanks
