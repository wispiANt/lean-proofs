module

public import Joined.AggregatePrivateSecondMoment
public import Joined.BoundedFieldDrift
public import Joined.BoundedRankSum
public import Joined.ConditionalAggregateResizeBound
public import Joined.PairProjectionFields

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks
set_option maxHeartbeats 900000

private theorem containing_resize_fiber_nonempty {n k : ℕ} (X : Row n)
    (hX : X.card ≤ k) (hk : k ≤ n) : ((slice n k).filter (X ⊆ ·)).Nonempty := by
  have hComp : Xᶜ.card = n-X.card := by rw [card_compl,Fintype.card_fin]
  obtain ⟨Y,hYX,hY⟩ := exists_subset_card_eq (s := Xᶜ) (n := k-X.card) (by omega)
  have hDisj : Disjoint X Y := disjoint_compl_right.mono_right hYX
  refine ⟨X ∪ Y,mem_filter.mpr ⟨?_,subset_union_left⟩⟩
  apply mem_powersetCard.mpr
  exact ⟨subset_univ _,by rw [card_union_of_disjoint hDisj,hY]; omega⟩

/-- The mean of the independent aggregate extensions conditional on
both central rows. -/
noncomputable def centralAggregateCoordinates {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hm : b.m ≤ a.n)
    (U : Row b.m) (V : Row b.N) (X : Row b.m) (Y : Row b.N) : ℝ :=
  ∑ z ∈ Ioc (-((M+M : ℕ) : ℤ)) (max 0 (L+L)),
    Last.Lev.realExpect (aggregateExtensions b (rankPairRow b hm (U ∪ X,V ∪ Y)) z)
      (aggregateTerm f z)

/-- The aggregate part of the conditional projection error is bounded
by a sum of the actual single-rank L² resize errors. -/
theorem central_aggregate_field_comparison {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g) (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (hSize : b.K+b.g = a.d) (hL : L ≤ (M : ℤ)) :
    let C := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (3/4))^j
    let A (U : Row b.m) (V : Row b.N) :=
      𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
        centralAggregateCoordinates f hm U V X Y
    let F (U : Row b.m) (V : Row b.N) :=
      ∑ z ∈ Ioc (-2*(M : ℤ)) (2*(M : ℤ)),
        ((pairContainingField f z).value b (rankPairRow b hm (U,V))-
          (pairContainingField f z).center)
    Real.sqrt (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g, (A U V-F U V)^2) ≤
      24*C*(M : ℝ)^2/min b.K b.g := by
  intro C A F
  let J := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
  let J₀ := Ioc (-2*(M : ℤ)) (max 0 (L+L))
  let R (z : ℤ) (U : Row b.m) (V : Row b.N) :=
    𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
      𝔼 W ∈ aggregateExtensions b (rankPairRow b hm (U ∪ X,V ∪ Y)) z, aggregateTerm f z W
  let Q (z : ℤ) (U : Row b.m) (V : Row b.N) :=
    (pairContainingField f z).value b (rankPairRow b hm (U,V))-(pairContainingField f z).center
  have hJ₀ : J₀ ⊆ J := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hz
    exact mem_Ioc.mpr ⟨h₁,by omega⟩
  have hHigh (z : ℤ) (hz : z ∈ J) (hz' : z ∉ J₀) : 0 < z ∧ 2*L < z := by
    obtain ⟨hz₁,_⟩ := mem_Ioc.mp hz
    have h : max 0 (L+L) < z := lt_of_not_ge fun H => hz' (mem_Ioc.mpr ⟨hz₁,H⟩)
    omega
  have hAQ (U : Row b.m) (V : Row b.N) : A U V-F U V = ∑ z ∈ J, (R z U V-Q z U V) := by
    have hClipped : A U V = ∑ z ∈ J₀, R z U V := by
      unfold A centralAggregateCoordinates
      rw [show (-((M+M : ℕ) : ℤ)) = -2*(M : ℤ) by push_cast; ring]
      change (𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
        ∑ z ∈ J₀, 𝔼 W ∈ aggregateExtensions b (rankPairRow b hm (U ∪ X,V ∪ Y)) z,
          aggregateTerm f z W) = _
      simp only [expect_sum_comm,R]
    have hFull : (∑ z ∈ J₀, R z U V) = ∑ z ∈ J, R z U V := by
      apply sum_subset hJ₀
      intro z hz hz'
      obtain ⟨hZ,hL'⟩ := hHigh z hz hz'
      simp only [R,aggregateTerm,aggregate_trial_above_clip f z hL',not_le.mpr hZ,if_false,sub_zero]
      simp
    rw [hClipped,hFull,show F U V = ∑ z ∈ J, Q z U V from rfl,
      sum_sub_distrib (fun z => R z U V) (fun z => Q z U V)]
  let D : ℝ := 6*C*(M : ℝ)/min b.K b.g
  have hC : 0 ≤ C := tsum_nonneg (fun _ => by positivity)
  have hD : 0 ≤ D := by positivity
  have hExt (z : ℤ) (hz : z ∈ J) :
      (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g, (R z U V-Q z U V)^2) ≤ D^2 := by
    obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp hz
    have hZ : |z| ≤ 2*(M : ℤ) := abs_le.mpr ⟨hz₁.le,hz₂⟩
    let k := (2*(b.K : ℤ)+z).toNat
    let l := (2*(b.g : ℤ)-z).toNat
    have hk : (k : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg (by omega)
    have hl : (l : ℤ) = 2*(b.g : ℤ)-z := Int.toNat_of_nonneg (by omega)
    let G : HiddenField a := { pairContainingField f z with test := aggregateTerm f z }
    have hG (W : Row a.n) : |G.test W| ≤ 1 := by
      obtain ⟨h₁,h₂⟩ := frozen_aggregate_trial_probability f hf z W
      unfold G aggregateTerm
      apply abs_le.mpr
      split_ifs <;> constructor <;> linarith
    have hSquare := (Real.sqrt_le_iff.mp (product_bounded_field_square_root hm G hG
      (by change k ≤ b.m; omega) (by change l ≤ b.N; omega))).2
    norm_num at hSquare
    have hLaw (U : Row b.m) (hU : U ∈ slice b.m b.K)
        (V : Row b.N) (hV : V ∈ slice b.N b.g) :
        Q z U V = 𝔼 A ∈ (slice b.m k).filter (U ⊆ ·), 𝔼 B ∈ (slice b.N l).filter (V ⊆ ·),
          aggregateTerm f z (rankPairRow b hm (A,B)) := by
      have hA : ((slice b.m k).filter (U ⊆ ·)).Nonempty := by
        exact containing_resize_fiber_nonempty U
          (by rw [(mem_powersetCard.mp hU).2]; omega) (by omega)
      have hB : ((slice b.N l).filter (V ⊆ ·)).Nonempty := by
        exact containing_resize_fiber_nonempty V
          (by rw [(mem_powersetCard.mp hV).2]; omega) (by omega)
      unfold Q
      rw [hidden_field_value_coordinates]
      have hPart {n d : ℕ} (X : Row n) : hiddenPartRows .contains d X =
          (slice n d).filter (X ⊆ ·) := by
        ext A
        simp only [hiddenPartRows,mem_filter]
      simp only [pairContainingField,hPart,Prod.fst,Prod.snd]
      change (𝔼 A ∈ (slice b.m k).filter (U ⊆ ·),
        𝔼 B ∈ (slice b.N l).filter (V ⊆ ·), aggregateTrialPass f z (rankPairRow b hm (A,B))) -
        (if z ≤ 0 then 1 else 0) = _
      simp only [aggregateTerm,expect_sub_distrib,expect_const hB,expect_const hA]
    have H := central_conditional_aggregate_resize_square hm M hKM hgM hKi hgi z hZ
      hSize (aggregateTerm f z)
    have hNum : 3*C*(|z| : ℤ)/min b.K b.g ≤ D := by
      unfold D
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hZR : (↑|z| : ℝ) ≤ 2*(M : ℝ) := by exact_mod_cast hZ
      nlinarith only [mul_le_mul_of_nonneg_left hZR (show 0 ≤ 3*C by positivity)]
    have h₁ := pow_le_pow_left₀ (show 0 ≤ 3*C*(↑|z| : ℝ)/min b.K b.g by positivity) hNum 2
    refine (le_of_eq ?_).trans (H.trans ((mul_le_of_le_one_right (sq_nonneg _) hSquare).trans h₁))
    exact expect_congr rfl fun U hU => expect_congr rfl fun V hV => by rw [hLaw U hU V hV]
  have H := bounded_rank_sum_l2 (slice b.m b.K) (slice b.N b.g) J
    (fun z U V => R z U V-Q z U V) D hD hExt
  rw [show (J.card : ℝ)*D = 24*C*(M : ℝ)^2/min b.K b.g by
    have hCard : J.card = 4*M := by
      rw [Int.card_Ioc]
      omega
    rw [hCard]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    unfold D
    ring] at H
  simp only [hAQ]
  exact H

end WindowRanks
