module

public import Joined.CentralAggregateMoments

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 360000

/-- Expanding the actual pair error allows each cross moment to use
the conditional aggregate mean, while its second moment retains the
sum of private extension variances. -/
theorem actual_pair_error_of_cross_bounds {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (e₁ e₂ eB : ℝ)
    (h₁ : centralPairMean f (fun o u v =>
      (f.cutoff o.1 u : ℝ)*((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ)))-e₁ ≤
      centralPairMean f (fun o u _ => (f.cutoff o.1 u : ℝ)*centralAggregateMean f o))
    (h₂ : centralPairMean f (fun o u v =>
      (f.cutoff o.2 v : ℝ)*((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ)))-e₂ ≤
      centralPairMean f (fun o _ v => (f.cutoff o.2 v : ℝ)*centralAggregateMean f o))
    (hB : (𝔼 o ∈ centralDisjointOrders b, ((centralAggregateMean f o)^2+centralAggregateVariance f o)) ≤
      centralPairMean f (fun o u v => ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ))^2)+eB) :
    pairAggregateError f ≤ 2*(e₁+e₂)+eB := by
  let S := centralDisjointOrders b
  let X (o : ChainOrders b × ChainOrders b) (u : Fin f.count) := (f.cutoff o.1 u : ℝ)
  let Y (o : ChainOrders b × ChainOrders b) (v : Fin f.count) := (f.cutoff o.2 v : ℝ)
  let B := centralAggregateMean f
  let V := centralAggregateVariance f
  let θ (o : ChainOrders b × ChainOrders b) (u v : Fin f.count) := f.weight u*f.weight v
  have hMass (o : ChainOrders b × ChainOrders b) (a : ℝ) : (∑ u, ∑ v, θ o u v*a) = a := by
    simp only [θ,mul_assoc,← mul_sum,← sum_mul,hf.2.1,one_mul]
  have hPair (o : ChainOrders b × ChainOrders b) :
      (∑ u, ∑ v, θ o u v*(X o u+Y o v-B o)^2)+V o =
      (∑ u, ∑ v, θ o u v*(X o u+Y o v)^2)+
        ((B o)^2+V o)-2*((∑ u, ∑ v, θ o u v*(X o u*B o))+
          (∑ u, ∑ v, θ o u v*(Y o v*B o))) := by
    rw [← hMass o ((B o)^2)]
    have hPoly (u v : Fin f.count) :
        θ o u v*(X o u+Y o v-B o)^2 =
        θ o u v*(X o u+Y o v)^2+θ o u v*(B o)^2-
          2*(θ o u v*(X o u*B o)+θ o u v*(Y o v*B o)) := by ring
    have hSum := sum_congr (s₁ := (univ : Finset (Fin f.count))) rfl
      (fun u _ => sum_congr (s₁ := (univ : Finset (Fin f.count))) rfl (fun v _ => hPoly u v))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hSum
    rw [hSum]
    ring
  have hA : pairAggregateError f =
      centralPairMean f (fun o u v => (X o u+Y o v)^2)+
        (𝔼 o ∈ S, ((B o)^2+V o))-
        2*(centralPairMean f (fun o u _ => X o u*B o)+
          centralPairMean f (fun o _ v => Y o v*B o)) := by
    calc
      _ = Window.expectation S (fun o => (∑ u, ∑ v, θ o u v*(X o u+Y o v-B o)^2)+V o) := rfl
      _ = 𝔼 o ∈ S, ((∑ u, ∑ v, θ o u v*(X o u+Y o v-B o)^2)+V o) := by
        exact (expect_eq_sum_div_card _ _).symm
      _ = _ := by
        simp only [hPair,expect_sub_distrib,expect_add_distrib,← mul_expect]
        rfl
  have hSecond : centralPairMean f (fun o u v => (X o u+Y o v)^2) =
      centralPairMean f (fun o u v => X o u*(X o u+Y o v))+
        centralPairMean f (fun o u v => Y o v*(X o u+Y o v)) := by
    unfold centralPairMean
    change (𝔼 o ∈ S, (∑ u, ∑ v, θ o u v*(X o u+Y o v)^2)) = _
    simp only [← expect_add_distrib,← sum_add_distrib]
    refine expect_congr rfl (fun o _ => sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_)))
    ring
  refine hA.le.trans ?_
  have h₁' : centralPairMean f (fun o u v => X o u*(X o u+Y o v))-e₁ ≤
      centralPairMean f (fun o u _ => X o u*B o) := h₁
  have h₂' : centralPairMean f (fun o u v => Y o v*(X o u+Y o v))-e₂ ≤
      centralPairMean f (fun o _ v => Y o v*B o) := h₂
  have hB' : (𝔼 o ∈ S, ((B o)^2+V o)) ≤
      centralPairMean f (fun o u v => (X o u+Y o v)^2)+eB := hB
  linarith only [h₁',h₂',hB',hSecond]

end WindowRanks
