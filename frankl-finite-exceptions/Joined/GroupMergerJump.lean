module

public import Joined.GroupFirstStop
public import Joined.GroupJointOverlap
public import Joined.MergerOverlapAverage

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowRanks

open Classical in
noncomputable def groupPassWeight {a : Parameters} {b : Split a} {r M : ℕ}
    (D : GroupRankTests b r M) (j : ℤ)
    (X : Row ((univ : Row a.n) ∩ initialSegment a.n b.m).card ×
      Row ((univ : Row a.n) \ initialSegment a.n b.m).card) : ℝ :=
  let e := (((univ : Row a.n) ∩ initialSegment a.n b.m).orderEmbOfFin rfl).toEmbedding
  let f := (((univ : Row a.n) \ initialSegment a.n b.m).orderEmbOfFin rfl).toEmbedding
  ∑ u, D.weight u * (if D.pass u j (X.1.map e ∪ X.2.map f) then 1 else 0)

protected theorem groupPassWeight_mem {a : Parameters} {b : Split a} {r M : ℕ}
    (D : GroupRankTests b r M) (hD : D.Valid) (j : ℤ) (X : _ × _) :
    groupPassWeight D j X ∈ Set.Icc 0 1 := by
  classical
  unfold groupPassWeight
  constructor
  · exact sum_nonneg fun u _ => mul_nonneg (hD.1 u) (by split_ifs <;> norm_num)
  · refine (sum_le_sum (fun u _ => ?_)).trans_eq hD.2.1
    split_ifs
    · simp only [mul_one,le_refl]
    · simpa only [mul_zero] using hD.1 u

protected theorem groupPassProduct_mul {a : Parameters} {b : Split a} {r t M : ℕ}
    (D : GroupRankTests b r M) (E : GroupRankTests b t M) (i j : ℤ)
    (p : _ × _) (q : _ × _) :
    groupPassProduct D E i j p q = groupPassWeight D i (p.1,q.1) * groupPassWeight E j (p.2,q.2) := by
  classical
  unfold groupPassProduct groupPassWeight
  rw [sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  dsimp only
  split_ifs <;> simp_all

private theorem initial_order_slice {m k : ℕ} (h : k ≤ m) (f : Row m → ℝ) :
    (𝔼 o : Equiv.Perm (Fin m), f (orderedSegment (Function.Embedding.refl _) o 0 k)) =
      𝔼 X ∈ slice m k, f X := by
  let A : Row m := univ.map (Fin.castLEEmb h)
  have hA : A ∈ slice m k := mem_powersetCard.mpr ⟨subset_univ _,by simp [A]⟩
  rw [← WindowTree.uniform_permuted_row hA f]
  apply expect_congr rfl
  intro o _
  congr 1
  have hfilter : (univ.filter fun x : Fin m => x.val < k) = A := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    change x.val < k ↔ x ∈ (univ : Finset (Fin k)).map (Fin.castLEEmb h)
    constructor
    · intro hx
      apply mem_map.mpr
      exact ⟨⟨x.val,hx⟩,mem_univ _,Fin.ext rfl⟩
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact i.isLt
  rw [orderedSegment,Function.Embedding.trans_refl]
  simp only [zero_le,zero_add,true_and,hfilter]
  rw [map_eq_image]
  rfl

protected theorem group_survival_as_slice {a : Parameters} {b : Split a} {r M : ℕ}
    (D : GroupRankTests b r M) (j : ℤ) (hj : j ∈ Icc D.low D.high)
    (hNest : ∀ o u x y, D.low ≤ x → x ≤ y → y ≤ D.high →
      D.pass u y (D.row o 0 0 y) → D.pass u x (D.row o 0 0 x))
    (hm : startInside b r j ≤ ((univ : Row a.n) ∩ initialSegment a.n b.m).card)
    (hN : startOutside b r j ≤ ((univ : Row a.n) \ initialSegment a.n b.m).card) :
    groupSurvival D j = expectation
      (slice ((univ : Row a.n) ∩ initialSegment a.n b.m).card (startInside b r j) ×ˢ
       slice ((univ : Row a.n) \ initialSegment a.n b.m).card (startOutside b r j))
      (groupPassWeight D j) := by
  classical
  let I := initialSegment a.n b.m
  let m := ((univ : Row a.n) ∩ I).card
  let N := ((univ : Row a.n) \ I).card
  let A := startInside b r j
  let B := startOutside b r j
  let block {q : ℕ} (k : ℕ) (o : Equiv.Perm (Fin q)) :=
    orderedSegment (Function.Embedding.refl _) o 0 k
  simp only [groupSurvival,groupMean]
  have h₁ : (fun o : FullPartOrders b => ∑ u, D.weight u * (if j ≤ D.stop o 0 0 u then 1 else 0)) =
      fun o => groupPassWeight D j (block A o.1,block B o.2) := by
    funext o
    simp only [group_stop_survival D o 0 0 _ j hj (hNest o _)]
    unfold groupPassWeight
    apply sum_congr rfl
    intro u _
    simp only [GroupRankTests.row,aggregateSegment,block,orderedSegment,A,B,startInside,startOutside, map_map,
      Function.Embedding.trans_refl]
    rfl
  rw [h₁]
  simp only [Window.expectation,← expect_eq_sum_div_card]
  change (𝔼 o : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
    groupPassWeight D j (block A o.1,block B o.2)) = _
  rw [← univ_product_univ,expect_product,expect_product]
  calc
    _ = 𝔼 o : Equiv.Perm (Fin m), 𝔼 Y ∈ slice N B, groupPassWeight D j (block A o,Y) :=
      expect_congr rfl fun o _ => initial_order_slice hN _
    _ = _ := by
      exact initial_order_slice hm (fun X => 𝔼 Y ∈ slice N B, groupPassWeight D j (X,Y))

set_option maxHeartbeats 800000 in
/-- Apply the inside one-overlap operator to the actual delayed
rank tests, averaging the independent private coins before centering. -/
theorem group_merger_jump_l2 {a : Parameters} {b : Split a} {r t M : ℕ}
    (D : GroupRankTests b r M) (E : GroupRankTests b t M) (i j : ℤ)
    (hD : D.Valid) (hE : E.Valid) (hi : i ∈ Icc D.low D.high) (hj : j ∈ Icc E.low E.high)
    (hi₀ : D.low < i) (ha : 0 < ((r*b.K : ℕ) : ℤ)+i) (hb : 0 ≤ ((r*b.g : ℕ) : ℤ)-i)
    (hc : 0 < startInside b t j)
    (hm : startInside b r i + startInside b t j ≤
      ((univ : Row a.n) ∩ initialSegment a.n b.m).card)
    (hN : startOutside b r i + 1 + startOutside b t j ≤
      ((univ : Row a.n) \ initialSegment a.n b.m).card)
    (hND : ∀ o u x y, D.low ≤ x → x ≤ y → y ≤ D.high →
      D.pass u y (D.row o 0 0 y) → D.pass u x (D.row o 0 0 x))
    (hNE : ∀ o u x y, E.low ≤ x → x ≤ y → y ≤ E.high →
      E.pass u y (E.row o 0 0 y) → E.pass u x (E.row o 0 0 x))
    (L : ℝ) (hL : 0 ≤ L)
    (hOp : ∀ g : Row ((univ : Row a.n) ∩ initialSegment a.n b.m).card → ℝ,
      lNorm (slice _ (startInside b r i)) 2
        (fun X => expectation (overlapSlice X (startInside b t j) 1) g -
                  expectation (overlapSlice X (startInside b t j) 0) g) ≤
      L * lNorm (slice _ (startInside b t j)) 2 g) :
    |groupJoint D E false i j - groupJoint D E true i j| ≤
      L * (Real.sqrt (groupSurvival D i * (1-groupSurvival D i)) *
        Real.sqrt (groupSurvival E j * (1-groupSurvival E j))) := by
  rw [group_joint_disjoint_product D E i j hm (by omega),
    group_joint_earlier_overlap D E i j hi₀ ha hb hc (by omega) hN]
  simp_rw [WindowRanks.groupPassProduct_mul]
  rw [WindowRanks.group_survival_as_slice D i hi hND (by omega) (by omega),
    WindowRanks.group_survival_as_slice E j hj hNE (by omega) (by omega)]
  exact merger_overlap_product_l2 (by unfold startInside; omega) hc hm (by omega) L hL hOp
    (groupPassWeight D i) (groupPassWeight E j)
    (fun X _ => WindowRanks.groupPassWeight_mem D hD i X) (fun X _ => WindowRanks.groupPassWeight_mem E hE j X)

end WindowRanks
