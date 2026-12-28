module

public import Joined.Tree.CurvatureActualPairProjection
public import Joined.Tree.CurvatureTwoPartCoordinates

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

private theorem curvature_expect_square {Ω : Type*} (T : Finset Ω) (hT : T.Nonempty) (W : Ω → ℝ) :
    (𝔼 x ∈ T, W x)^2 ≤ (𝔼 x ∈ T, (W x)^2) := by
  have h := expect_mul_sq_le_sq_mul_sq T W (fun _ => (1 : ℝ))
  simpa only [mul_one,one_pow,expect_const hT] using h

private theorem curvature_expect_two_square {α β : Type*} (S : Finset α) (T : Finset β)
    (hS : S.Nonempty) (hT : T.Nonempty) (F G : α → β → ℝ) :
    ((𝔼 x ∈ S, 𝔼 y ∈ T, F x y)-(𝔼 x ∈ S, 𝔼 y ∈ T, G x y))^2 ≤
      (𝔼 x ∈ S, 𝔼 y ∈ T, (F x y-G x y)^2) := by
  let W (x : α) := 𝔼 y ∈ T, (F x y-G x y)
  have hW (x : α) : W x = (𝔼 y ∈ T, F x y)-(𝔼 y ∈ T, G x y) := expect_sub_distrib T (F x) (G x)
  have he : (𝔼 x ∈ S, W x) = (𝔼 x ∈ S, 𝔼 y ∈ T, F x y)-(𝔼 x ∈ S, 𝔼 y ∈ T, G x y) :=
    (expect_congr rfl fun x _ => hW x).trans
      (expect_sub_distrib S (fun x => 𝔼 y ∈ T, F x y) (fun x => 𝔼 y ∈ T, G x y))
  have hpt (x : α) (_ : x ∈ S) : (W x)^2 ≤ 𝔼 y ∈ T, (F x y-G x y)^2 :=
    curvature_expect_square T hT (fun y => F x y-G x y)
  exact (congrArg (fun t : ℝ => t^2) he.symm).trans_le
    ((curvature_expect_square S hS W).trans (expect_le_expect hpt))

set_option maxHeartbeats 900000 in
/-- Conditioning the aggregate-test error on the first central
row can only decrease its second moment. -/
theorem curvature_union_jensen {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (A B : Row b.m → Row b.N → ℝ) :
    let U (o : ChainOrders b) := orderedPrefix o.1 b.K
    let V (o : ChainOrders b) := orderedPrefix o.2 b.g
    let F (X : Row b.m) (Y : Row b.N) :=
      Last.Lev.realExpect (Xᶜ.powersetCard b.K) (fun X' =>
        Last.Lev.realExpect (Yᶜ.powersetCard b.g) (fun Y' => A (X∪X') (Y∪Y')))
    let G (X : Row b.m) (Y : Row b.N) :=
      Last.Lev.realExpect (Xᶜ.powersetCard b.K) (fun X' =>
        Last.Lev.realExpect (Yᶜ.powersetCard b.g) (fun Y' => B (X∪X') (Y∪Y')))
    f.average (fun o _ => (F (U o) (V o)-G (U o) (V o))^2) ≤
      (𝔼 X ∈ slice b.m (b.K+b.K), 𝔼 Y ∈ slice b.N (b.g+b.g), (A X Y-B X Y)^2) := by
  intro U V F G
  let H (X : Row b.m) (Y : Row b.N) (X' : Row b.m) (Y' : Row b.N) :=
    A (X∪X') (Y∪Y')-B (X∪X') (Y∪Y')
  let J (X : Row b.m) (Y : Row b.N) :=
    𝔼 X' ∈ Xᶜ.powersetCard b.K, 𝔼 Y' ∈ Yᶜ.powersetCard b.g, (H X Y X' Y')^2
  have hc : centralPairMean f (fun o _ _ =>
      (A (U o.1∪U o.2) (V o.1∪V o.2)-B (U o.1∪U o.2) (V o.1∪V o.2))^2) =
      f.average (fun o _ => J (U o) (V o)) := by
    have h := curvature_pair_left_condition f hf hm hI hO (fun _ _ => 1)
      (fun X Y X' Y' => (H X Y X' Y')^2)
    dsimp only at h
    simp only [one_mul] at h
    exact h
  have hz := curvature_pair_union_coordinates f hf hm hI hO (fun X Y => (A X Y-B X Y)^2)
  have hh : f.average (fun o _ => J (U o) (V o)) =
      𝔼 X ∈ slice b.m (b.K+b.K), 𝔼 Y ∈ slice b.N (b.g+b.g), (A X Y-B X Y)^2 :=
    hc.symm.trans hz
  apply le_trans ?_ hh.le
  unfold PrivateRankTests.average Window.expectation
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun o _ => sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hf.1 t)
  let X := U o
  let Y := V o
  have hCard {n k : ℕ} (hk : k ≤ n) (q : Equiv.Perm (Fin n)) :
      (orderedPrefix q k).card = k := by
    have he : orderedPrefix q k = (initialSegment n k).map q.toEmbedding := by
      ext x
      simp [orderedPrefix,initialSegment,mem_map_equiv]
    rw [he,card_map]
    exact Last.card_inside hk
  have hX : X.card = b.K := hCard (by omega) o.1
  have hY : Y.card = b.g := hCard (by omega) o.2
  have hX' : (Xᶜ.powersetCard b.K).Nonempty := powersetCard_nonempty.mpr (by
    rw [card_compl,hX]; simp; omega)
  have hY' : (Yᶜ.powersetCard b.g).Nonempty := powersetCard_nonempty.mpr (by
    rw [card_compl,hY]; simp; omega)
  change (F X Y-G X Y)^2 ≤ J X Y
  exact curvature_expect_two_square (Xᶜ.powersetCard b.K) (Yᶜ.powersetCard b.g) hX' hY'
    (fun X' Y' => A (X∪X') (Y∪Y')) (fun X' Y' => B (X∪X') (Y∪Y'))

end WindowTree
