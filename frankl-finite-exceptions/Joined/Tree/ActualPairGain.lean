module

public import Joined.Tree.ClippedGroupMean
public import Joined.Tree.FrozenPairCertificate
public import Joined.Tree.SignedCutoffMean

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The gain computed with the actual two-part conditional aggregate
law and two independent first-stop trials. -/
noncomputable def CompletedOrderData.pairGain {m N n : ℕ} (A : CompletedOrderData m N n) : ℝ := by
  letI : CharZero ℝ := poolExpectCharZero
  exact ∑ z ∈ Ioc (-(A.M : ℤ)-A.M) ((A.L : ℤ)+A.L),
    𝔼 U ∈ slice m (2*(A.K : ℤ)+z).toNat,
      𝔼 V ∈ slice N (2*(A.g : ℤ)-z).toNat,
        let H := frozenPairProbability A.inside A.outside A.K A.g A.M A.L
          (clippedPartition A.family (univ.map A.inside) 1 (A.K+A.g) (A.K-A.M) (A.K+A.L)) z U V
        H*(1-H)

set_option maxHeartbeats 1200000 in
/-- The two-trial gain increases the actual pair cutoff mean above
the mean of the single greedy read. -/
theorem actual_pair_cutoff_gain {m N n r : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hLM : A.L ≤ A.M) (hrows : 10 ≤ 3*r)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) :
    (𝔼 π, (A.initialGreedy 1 1 π : ℝ))+A.pairGain ≤
      𝔼 π, (A.clippedCutoff 2 π : ℝ) := by
  let I := univ.map A.inside
  let test (b : ℕ) := clippedPartition A.family I b (A.K+A.g) (A.K-A.M) (A.K+A.L)
  let lo := -(A.M : ℤ)-A.M
  let hi := (A.L : ℤ)+A.L
  let Z := Ioc lo hi
  let H z U V := frozenPairProbability A.inside A.outside A.K A.g A.M A.L (test 1) z U V
  let X := A.initialGreedy 1 1
  let Y := A.clippedCutoff 2
  have hL : A.L ≤ A.g := by omega
  have hK : A.M ≤ A.K := by omega
  have hclip : lo ≤ hi := by dsimp [lo,hi]; omega
  have hlo : A.lo 2 = lo := by dsimp [CompletedOrderData.lo,lo]; ring
  have hhi : A.hi 2 = hi := by dsimp [CompletedOrderData.hi,hi]; ring
  have hclip₁ : -(A.M : ℤ) ≤ A.L := by omega
  have hrp : 5*(1+1) ≤ 3*r := hrows
  have hroom := greedy_room_of_group_size r 1 1 A.K A.g A.L A.M m N hrp hLM hMK hMg hI hO
  simp only [Nat.cast_one,neg_one_mul,one_mul] at hroom
  have hsize (z : ℤ) (hz : z ∈ Icc lo hi) : 0 ≤ 2*(A.K : ℤ)+z ∧
      2*(A.K : ℤ)+z ≤ m ∧ 0 ≤ 2*(A.g : ℤ)-z ∧ 2*(A.g : ℤ)-z ≤ N := by
    rw [← hlo,← hhi] at hz
    exact completed_prefix_sizes A hrows hLM hMK hMg hI hO z hz
  have hX (π : OrderPair m N) : X π ∈ Icc lo hi := by
    have h := clipped_group_greedy_dominated (a := 1) (b := 1) A hD hd hsep hLM hrows hMK hMg hI hO π
    have hy : Y π ≤ hi := by
      rw [← hhi]
      exact (lastPassing_bounds (by rwa [hlo,hhi]) (fun z => test 2 (A.pool 2 π z))).2
    refine mem_Icc.mpr ⟨?_,h.trans hy⟩
    have ht := (lastPassing_bounds hclip₁ (fun z =>
      test 1 (chainPool (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside) A.K A.g z))).1
    let i := min (lastPassing (-(A.M : ℤ)) A.L (fun z =>
      test 1 (chainPool (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside) A.K A.g z))) (A.L : ℤ)
    have hq := (lastPassing_bounds hclip₁ (fun z =>
      test 1 (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
        ((A.K : ℤ)+i).toNat ((A.g : ℤ)-i).toNat A.K A.g z))).1
    simpa only [X,CompletedOrderData.initialGreedy,greedyRankCutoffs,CompletedOrderData.lo,
      CompletedOrderData.hi,Nat.cast_one,neg_one_mul,one_mul,test,I,i,lo,sub_eq_add_neg] using
      (add_le_add (le_min ht hclip₁) (le_min hq hclip₁))
  have hmeanX := signed_integer_mean_from_survival lo hi hclip X hX
  have hY (π : OrderPair m N) : (Y π : ℝ) = (lo : ℝ)+
      ∑ z ∈ Z, if test 2 (A.pool 2 π z) then (1 : ℝ) else 0 := by
    let σ := π.1.toEmbedding.trans A.inside
    let τ := π.2.toEmbedding.trans A.outside
    have hσ : univ.map σ = I := permuted_order_labels _ _
    have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
    have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hσ,hτ]
    have hs' : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y := by rwa [hσ,hτ]
    have hn := clipped_chainBlock_nesting (b := 2) (K := A.K) (g := A.g) (L := A.L)
      σ τ hd' hs' hD hK 0 0
      (fun z hz => by
        have h := hsize z (by rwa [← hlo,← hhi])
        simpa using h)
    have hn' : ∀ z t, lo < z → z ≤ t → t ≤ hi →
        test 2 (A.pool 2 π t) → test 2 (A.pool 2 π z) := by
      intro z t hz hzt hth ht
      have hz' : -(2 : ℤ)*A.M ≤ z := by dsimp [lo] at hz; omega
      have ht' : t ≤ (2 : ℤ)*A.L := by dsimp [hi] at hth; omega
      simp only [chainBlock_zero,hσ] at hn
      exact hn z t hz' hzt ht' ht
    change ((lastPassing (A.lo 2) (A.hi 2) (fun z => test 2 (A.pool 2 π z)) : ℤ) : ℝ) = _
    rw [hlo,hhi,lastPassing_rank_sum hclip _ hn']
    simp only [Int.cast_add,Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_one,Z]
  have hmeanY := expect_congr (s := (univ : Finset (OrderPair m N))) rfl (fun π _ => hY π)
  rw [expect_add_distrib,Fintype.expect_const,expect_sum_comm] at hmeanY
  rw [hmeanX,hmeanY]
  change (lo : ℝ)+(∑ z ∈ Z, 𝔼 π, if z ≤ X π then (1 : ℝ) else 0)+
      (∑ z ∈ Z, 𝔼 U ∈ slice m (2*(A.K : ℤ)+z).toNat,
        𝔼 V ∈ slice N (2*(A.g : ℤ)-z).toNat, H z U V*(1-H z U V)) ≤ _
  rw [add_assoc,← sum_add_distrib]
  apply add_le_add le_rfl
  refine sum_le_sum fun z hz => ?_
  have hz' : z ∈ Icc lo hi := mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩
  have hzsize := hsize z hz'
  have hn₁ (π : OrderPair m N) : ∀ i j, -(A.M : ℤ) < i → i ≤ j → j ≤ A.L →
      test 1 (A.pool 1 π j) → test 1 (A.pool 1 π i) := by
    let σ := π.1.toEmbedding.trans A.inside
    let τ := π.2.toEmbedding.trans A.outside
    have hσ : univ.map σ = I := permuted_order_labels _ _
    have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
    have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hσ,hτ]
    have hs' : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y := by rwa [hσ,hτ]
    have hn := clipped_chainBlock_nesting (b := 1) (K := A.K) (g := A.g) (L := A.L)
      σ τ hd' hs' hD hK 0 0
      (fun z hz => by
        have h := completed_prefix_sizes A (b := 1) (by omega : 5*1 ≤ 3*r)
          hLM hMK hMg hI hO z hz
        simpa using h)
    simp only [Nat.cast_one,neg_one_mul,one_mul,hσ,chainBlock_zero] at hn
    intro i j hi hij hj hp
    have hp' := (by simpa only [CompletedOrderData.pool,Nat.one_mul,σ,τ,test] using hp :
      clippedPartition A.family I 1 (A.K+A.g) (A.K-A.M) (A.K+A.L) (chainPool σ τ A.K A.g j))
    simpa only [CompletedOrderData.pool,Nat.one_mul,σ,τ,test] using hn i j hi.le hij hj hp'
  have hn₂ (π : OrderPair m N) (k : ℤ) (hk : k ∈ Icc (-(A.M : ℤ)) (A.L : ℤ)) :
      ∀ i j, -(A.M : ℤ) < i → i ≤ j → j ≤ A.L →
        test 1 (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
          ((A.K : ℤ)+k).toNat ((A.g : ℤ)-k).toNat A.K A.g j) →
        test 1 (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
          ((A.K : ℤ)+k).toNat ((A.g : ℤ)-k).toNat A.K A.g i) := by
    let σ := π.1.toEmbedding.trans A.inside
    let τ := π.2.toEmbedding.trans A.outside
    have hσ : univ.map σ = I := permuted_order_labels _ _
    have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
    have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hσ,hτ]
    have hs' : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y := by rwa [hσ,hτ]
    have hn := clipped_chainBlock_nesting (b := 1) (K := A.K) (g := A.g) (L := A.L)
      σ τ hd' hs' hD hK ((A.K : ℤ)+k).toNat ((A.g : ℤ)-k).toNat
      (fun i hi' => by
        have hi'' : i ∈ Icc (-(A.M : ℤ)) (A.L : ℤ) := by simpa using hi'
        obtain ⟨_,_,hwi,hwo,hi,ho⟩ := hroom k i hk hi''
        simpa only [Nat.one_mul] using And.intro hwi (And.intro hi (And.intro hwo ho)))
    simp only [Nat.cast_one,neg_one_mul,one_mul,hσ] at hn
    intro i j hi hij hj hp
    exact hn i j hi.le hij hj hp
  have hGreedy := frozen_pair_probability_marginal A.inside A.outside (test 1) z hz'
    (by omega) (by omega) hK hL
    (fun π => by simpa only [CompletedOrderData.pool,Nat.one_mul] using hn₁ π) hn₂
  have hG : (𝔼 π, if z ≤ X π then (1 : ℝ) else 0) =
      𝔼 U ∈ slice m (2*(A.K : ℤ)+z).toNat, 𝔼 V ∈ slice N (2*(A.g : ℤ)-z).toNat,
        H z U V := by
    simpa only [X,H,CompletedOrderData.initialGreedy,CompletedOrderData.lo,CompletedOrderData.hi,
      Nat.cast_one,neg_one_mul,one_mul,test,I] using hGreedy
  have hp : (𝔼 π, if test 2 (A.pool 2 π z) then (1 : ℝ) else 0) =
      𝔼 U ∈ slice m (2*(A.K : ℤ)+z).toNat, 𝔼 V ∈ slice N (2*(A.g : ℤ)-z).toNat,
        if test 2 (U.map A.inside ∪ V.map A.outside) then (1 : ℝ) else 0 := by
    have hp' := uniform_group_chain_pool (K := 2*A.K) (g := 2*A.g) (z := z)
      (by push_cast; exact hzsize.2.1) (by push_cast; exact hzsize.2.2.2)
      A.inside A.outside (fun R => if test 2 R then (1 : ℝ) else 0)
    refine (Eq.trans ?_ hp').trans ?_
    · exact expect_congr rfl (fun _ _ => rfl)
    · rw [productSlice,expect_product]
      push_cast
      refine expect_congr rfl fun U _ => expect_congr rfl fun V _ => ?_
      rfl
  rw [hG,hp,← expect_add_distrib]
  refine expect_le_expect fun U hU => ?_
  rw [← expect_add_distrib]
  refine expect_le_expect fun V hV => ?_
  exact frozen_pair_two_trial_partition A.family A.inside A.outside hd z hz' U V
    (mem_powersetCard.mp hU).2.symm (mem_powersetCard.mp hV).2.symm hK hL

end WindowTree
