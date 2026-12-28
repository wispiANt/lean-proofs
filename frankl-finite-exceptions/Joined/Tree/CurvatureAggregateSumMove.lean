module

public import Joined.AggregatePrivateSecondMoment
public import Joined.Tree.CurvatureActualAggregateWeight

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Sum the actual rank transports and express the new weights on
the unconditional tested aggregates. The full clip includes the
upper constant extension when the original cutoff is negative. -/
theorem curvature_actual_aggregate_sum_move {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hI₀ : b.K+b.K ≤ b.m) (hO₀ : b.g+b.g ≤ b.N) (hSize : b.K+b.g = a.d)
    (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
    (c : Fin a.n → ℝ) (h : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hRoom : ∀ z : ℤ, |z| ≤ 2*M →
      0 ≤ 2*(b.K : ℤ)+z ∧ 2*(b.K : ℤ)+z ≤ b.m ∧
      0 ≤ 2*(b.g : ℤ)-z ∧ 2*(b.g : ℤ)-z ≤ b.N) :
    let J := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
    let R (o : ChainOrders b × ChainOrders b) := (chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0
    (∀ z ∈ J,
      |𝔼 o ∈ centralDisjointOrders b, 𝔼 X ∈ aggregateExtensions b (R o) z, aggregateTerm f z X*
        (h (score c (R o))-h (score c X))| ≤ B) →
    |(𝔼 o ∈ centralDisjointOrders b, h (score c (R o))*centralAggregateMean f o)-
      ∑ z ∈ J, 𝔼 X ∈ aggregateRank b z, aggregateTerm f z X*h (score c X)| ≤ 4*M*B := by
  intro J R hMove
  have hTop : max 0 (L+L) ≤ 2*(M : ℤ) := by omega
  let I := Ioc (-2*(M : ℤ)) (max 0 (L+L))
  have hI : I ⊆ J := Ioc_subset_Ioc_right hTop
  have hzero (o : ChainOrders b × ChainOrders b) (z : ℤ) (hz : z ∈ J) (hz' : z ∉ I) :
      Window.expectation (aggregateExtensions b (R o) z) (aggregateTerm f z) = 0 := by
    have hzLo := (mem_Ioc.mp hz).1
    have hzHi := (mem_Ioc.mp hz).2
    have hzTop : max 0 (L+L) < z := by
      by_contra! hn
      exact hz' (mem_Ioc.mpr ⟨hzLo,hn⟩)
    rw [Window.expectation,← expect_eq_sum_div_card]
    refine (expect_congr rfl (g := fun _ => 0) fun X hX => ?_).trans ?_
    · unfold aggregateTerm
      rw [aggregate_trial_above_clip f z (by omega) X,if_neg (by omega),sub_zero]
    · simp [expect_eq_sum_div_card]
  have hA (o : ChainOrders b × ChainOrders b) : centralAggregateMean f o =
      ∑ z ∈ J, 𝔼 X ∈ aggregateExtensions b (R o) z, aggregateTerm f z X := by
    unfold centralAggregateMean
    rw [show -(((M+M : ℕ) : ℤ)) = -2*(M : ℤ) by push_cast; ring]
    change (∑ z ∈ I, Window.expectation (aggregateExtensions b (R o) z) (aggregateTerm f z)) = _
    rw [sum_subset hI (fun z hz hzi => hzero o z hz hzi)]
    simp only [Window.expectation,expect_eq_sum_div_card]
  have hMarg (z : ℤ) (hz : z ∈ J) :
      (𝔼 o ∈ centralDisjointOrders b, 𝔼 X ∈ aggregateExtensions b (R o) z, aggregateTerm f z X*h (score c X)) =
        𝔼 X ∈ aggregateRank b z, aggregateTerm f z X*h (score c X) := by
    have hiz := mem_Ioc.mp hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hRoom z (abs_le.mpr ⟨hiz.1.le,hiz.2⟩)
    let k := (2*(b.K : ℤ)+z).toNat
    let l := (2*(b.g : ℤ)-z).toNat
    have hk : (k : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg h₁
    have hl : (l : ℤ) = 2*(b.g : ℤ)-z := Int.toNat_of_nonneg h₃
    have hkl : k+l = a.d+a.d := by omega
    have hf' : if 0 ≤ z then b.K+b.K ≤ k ∧ l ≤ b.g+b.g else k ≤ b.K+b.K ∧ b.g+b.g ≤ l := by
      split_ifs <;> omega
    exact central_aggregate_extension_marginal hm hI₀ hO₀ k l z hkl hk hf'
      (fun X => aggregateTerm f z X*h (score c X))
  have hE :
      (𝔼 o ∈ centralDisjointOrders b, h (score c (R o))*centralAggregateMean f o) =
      ∑ z ∈ J, 𝔼 o ∈ centralDisjointOrders b, 𝔼 X ∈ aggregateExtensions b (R o) z,
        aggregateTerm f z X*h (score c (R o)) := by
    simp only [hA,mul_sum,expect_sum_comm]
    refine sum_congr rfl fun z _ => expect_congr rfl fun o _ => ?_
    rw [mul_expect]
    exact expect_congr rfl fun X _ => mul_comm _ _
  rw [hE,← sum_congr rfl hMarg,← sum_sub_distrib]
  have he (z : ℤ) :
      (𝔼 o ∈ centralDisjointOrders b, 𝔼 X ∈ aggregateExtensions b (R o) z,
        aggregateTerm f z X*h (score c (R o)))-
      (𝔼 o ∈ centralDisjointOrders b, 𝔼 X ∈ aggregateExtensions b (R o) z,
        aggregateTerm f z X*h (score c X)) =
      𝔼 o ∈ centralDisjointOrders b, 𝔼 X ∈ aggregateExtensions b (R o) z,
        aggregateTerm f z X*(h (score c (R o))-h (score c X)) := by
    simp only [mul_sub,expect_sub_distrib]
  simp only [he]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hMove).trans_eq ?_)
  have hcard : J.card = 4*M := by dsimp only [J]; rw [Int.card_Ioc]; omega
  simp only [sum_const,hcard,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]

end WindowTree
