module

public import Joined.Tree.PrivateRankEmbeddingLaw

@[expose] public section

open Finset Window WindowRanks LastTools
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The conditional rejection probability used by an actual private
row in the repartition experiment. -/
noncomputable def actualPrivateRejection {m N n : ℕ} (A : CompletedOrderData m N n) (j : ℕ)
    (U : Row m) (V : Row N) : ℝ :=
  letI : CharZero ℝ := Last.Lev.averagingCharZero
  𝔼 p ∈ privateTrialOrders A.K A.g false U V, if A.clippedCutoff 1 p < -(j : ℤ) then 1 else 0

theorem actual_private_rejection_unit_interval {m N n : ℕ} (A : CompletedOrderData m N n) (j : ℕ)
    (U : Row m) (V : Row N) (hU : U ∈ slice m A.K) (hV : V ∈ slice N A.g)
    (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N) :
    actualPrivateRejection A j U V ∈ Set.Icc 0 1 := by
  unfold actualPrivateRejection
  constructor
  · exact expect_nonneg fun _ _ => by split <;> norm_num
  · calc
      _ ≤ 𝔼 p ∈ privateTrialOrders A.K A.g false U V, (1 : ℝ) :=
        expect_le_expect fun p _ => by split <;> norm_num
      _ = _ := expect_const (private_trial_order_nonempty A.K A.g false U V hU hV hI hO) _

set_option maxHeartbeats 1100000 in
/-- For the positional rejection functions used by the actual
binary repartition, the sharp negative-rank degree-one estimate
carries over unchanged through the increasing part embeddings. -/
theorem actual_private_rejection_energy {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (F : Family a.n) (hF : Admissible a F) (hshift : Shifted F)
    (hK : v.K ≤ a.d) (hg : 0 < v.g) (hr : 1000 ≤ a.r)
    (hlo : a.r*v.K ≤ v.m) (hhi : v.m ≤ 2*a.r*v.K)
    (M L J q j : ℕ) (hj : 1 ≤ j) (hjK : 2*j ≤ v.K) (hroom : 2*(v.g+j) ≤ v.N)
    (hM : M ≤ v.K) (hL : L ≤ v.g) (hI : v.K+L ≤ v.m) (hO : v.g+M ≤ v.N)
    (hjM : j < M) (hsmall : 8000*v.reject F (j-1) ≤ 1) :
    let I := initialSegment a.n v.m
    let O := Iᶜ
    let red := I \ initialSegment a.n (a.r/500)
    let k := v.K-j
    let l := v.g+j
    let δ := (𝔼 XY ∈ I.powersetCard k ×ˢ O.powersetCard l, if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0)-
      (𝔼 XY ∈ red.powersetCard k ×ˢ O.powersetCard l, if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0)
    let A := clippedOrderData v hm F L M J q
    lowPositiveEnergy (univ : Row v.m) (univ : Row v.N) v.K v.g 1 (actualPrivateRejection A j) ≤
      4*(2*Real.sqrt 20*(8000*v.reject F (j-1))^(5/8 : ℝ)+Real.sqrt (2*δ))^2 := by
  intro I O red k l δ A
  let R (X Y : Row a.n) := 𝔼 U ∈ X.powersetCard k,
    𝔼 V ∈ (O.powersetCard l).filter (Y ⊆ ·), if U∪V ∉ F then (1 : ℝ) else 0
  let B := 2*Real.sqrt 20*(8000*v.reject F (j-1))^(5/8 : ℝ)+Real.sqrt (2*δ)
  have hV : 2*v.g ≤ v.N := by omega
  have hM' : 2*v.K ≤ v.m := by
    exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ a.r)).trans hlo
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg
    (mul_nonneg (by norm_num) (by unfold Split.reject; positivity)) _)) (Real.sqrt_nonneg _)
  have hI' : univ.map A.inside = I := map_orderEmbOfFin_univ ..
  have hO' : univ.map A.outside = O := map_orderEmbOfFin_univ ..
  have hpartI : I.card = v.m := by rw [← hI',card_map,card_univ,Fintype.card_fin]
  have hpartO : O.card = v.N := by rw [← hO',card_map,card_univ,Fintype.card_fin]
  refine low_projection_central_score_bound univ univ v.K v.g (by omega) hg
    (by simpa only [card_univ,Fintype.card_fin] using hM')
    (by simpa only [card_univ,Fintype.card_fin] using hV) (actualPrivateRejection A j) B hB ?_
  intro c d hc hd hc₂ hd₂
  let extend {m : ℕ} (e : Fin m ↪ Fin a.n) (f : Fin m → ℝ) (x : Fin a.n) :=
    if h : ∃ y, e y = x then f (Classical.choose h) else 0
  have hext {m : ℕ} (e : Fin m ↪ Fin a.n) (f : Fin m → ℝ) (x : Fin m) : extend e f (e x) = f x := by
    have h : ∃ y, e y = e x := ⟨x,rfl⟩
    exact (dif_pos h).trans (congrArg f (e.injective (Classical.choose_spec h)))
  let c' := extend A.inside c
  let d' := extend A.outside d
  have hcs (U : Row v.m) : (∑ x ∈ U.map A.inside,c' x) = ∑ x ∈ U,c x := by
    rw [sum_map]
    exact sum_congr rfl fun x _ => hext A.inside c x
  have hds (V : Row v.N) : (∑ x ∈ V.map A.outside,d' x) = ∑ x ∈ V,d x := by
    rw [sum_map]
    exact sum_congr rfl fun y _ => hext A.outside d y
  have hec : ∑ x ∈ I,(c' x)^2 = ∑ x,(c x)^2 := by
    rw [← hI',sum_map]
    exact sum_congr rfl fun x _ => congrArg (· ^ 2) (hext A.inside c x)
  have hed : ∑ y ∈ O,(d' y)^2 = ∑ y,(d y)^2 := by
    rw [← hO',sum_map]
    exact sum_congr rfl fun y _ => congrArg (· ^ 2) (hext A.outside d y)
  have hh := actual_central_rank_linear_bound v hm F hF hshift hK hg hr hlo hhi j hj hjK hroom hsmall c' d'
    (by change ∑ x ∈ I,c' x = 0; rwa [← hI',hcs]) (by change ∑ y ∈ O,d' y = 0; rwa [← hO',hds])
    (by change (v.K : ℝ)/I.card*(∑ x ∈ I,(c' x)^2) ≤ 1
        rw [hpartI,hec]
        simpa only [card_univ,Fintype.card_fin] using hc₂)
    (by change (v.g : ℝ)/O.card*(∑ y ∈ O,(d' y)^2) ≤ 1
        rw [hpartO,hed]
        simpa only [card_univ,Fintype.card_fin] using hd₂)
  have htest (U : Row v.m) (V : Row v.N) (hU : U ∈ slice v.m v.K) (hV : V ∈ slice v.N v.g) :
      actualPrivateRejection A j U V = R (U.map A.inside) (V.map A.outside) := by
    have h := actual_private_rejection_embedded v hm hK F hF hshift M L J q j hM hL hI hO hjM U V hU hV
    change actualPrivateRejection A j U V = _ at h
    rw [h,hO']
  let G (X Y : Row a.n) := R X Y*((∑ u ∈ X,c' u)+(∑ y ∈ Y,d' y))
  have hread :
      (𝔼 U ∈ slice v.m v.K, 𝔼 V ∈ slice v.N v.g,
        actualPrivateRejection A j U V*((∑ x ∈ U,c x)+(∑ y ∈ V,d y))) =
      𝔼 X ∈ I.powersetCard v.K, 𝔼 Y ∈ O.powersetCard v.g, G X Y := by
    calc
      _ = 𝔼 U ∈ slice v.m v.K, 𝔼 V ∈ slice v.N v.g, G (U.map A.inside) (V.map A.outside) :=
        expect_congr rfl fun U hU => expect_congr rfl fun V hV => by rw [htest U V hU hV]; simp only [G,hcs,hds]
      _ = 𝔼 U ∈ slice v.m v.K, 𝔼 Y ∈ O.powersetCard v.g, G (U.map A.inside) Y := by
        refine expect_congr rfl fun U _ => ?_
        rw [← hO']
        exact uniform_private_subset_map A.outside univ v.g _
      _ = _ := by
        rw [← hI']
        exact uniform_private_subset_map A.inside univ v.K (fun X => 𝔼 Y ∈ O.powersetCard v.g, G X Y)
  change |𝔼 U ∈ slice v.m v.K, 𝔼 V ∈ slice v.N v.g,
    actualPrivateRejection A j U V*((∑ x ∈ U,c x)+(∑ y ∈ V,d y))| ≤ B
  rw [hread]
  exact hh

end WindowTree
