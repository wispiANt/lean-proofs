module

public import Joined.BackwardHistoryTransition
public import Joined.ForwardChainHistory
public import Joined.PrivateProjectionEnergy
public import Joined.Tree.CurvatureActualCellBudgets
public import Joined.Tree.CurvatureHistoryEnergy
public import Joined.Tree.CurvatureScoreStep
public import Joined.UniformPrefix

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 850000 in
/-- The signed score step for two uniform labels, one drawn from
each of the specified cells. The bounds use each actual cell size. -/
theorem curvature_rank_cell_score_budget {m n k l : ℕ}
    (hk : 0 < k) (hkm : k < m) (hl : 0 < l) (hln : l < n)
    (c : Fin m → ℝ) (d : Fin n → ℝ)
    (hc : ∑ x,c x = 0) (hd : ∑ y,d y = 0)
    (P : ℝ) (hP : 0 < P) (a b : Bool) :
    let I (U : Row m) := if a then U else Uᶜ
    let O (V : Row n) := if b then V else Vᶜ
    let S := (∑ x,c x^2)/(m : ℝ)
    let T := (∑ y,d y^2)/(n : ℝ)
    let K := if a then k else m-k
    let L := if b then l else n-l
    (𝔼 U ∈ slice m k, 𝔼 V ∈ slice n l, |𝔼 x ∈ I U, 𝔼 y ∈ O V, (c x-d y)/P|) ≤
      (Real.sqrt (S/K)+Real.sqrt (T/L))/P ∧
    (𝔼 U ∈ slice m k, 𝔼 V ∈ slice n l, 𝔼 x ∈ I U, 𝔼 y ∈ O V, ((c x-d y)/P)^2) ≤
      2*(S+T)/P^2 := by
  intro I O S T K L
  have hSn : (slice m k).Nonempty := powersetCard_nonempty.mpr (by simpa using hkm.le)
  have hTn : (slice n l).Nonempty := powersetCard_nonempty.mpr (by simpa using hln.le)
  have hI (U : Row m) (hU : U ∈ slice m k) : (I U).Nonempty := by
    have h := (mem_powersetCard.mp hU).2
    cases a
    · rw [← card_pos]
      simp only [I,Bool.false_eq_true,ite_false,card_compl,Fintype.card_fin,h]
      omega
    · rw [← card_pos]
      simpa only [I,ite_true,h]
  have hO (V : Row n) (hV : V ∈ slice n l) : (O V).Nonempty := by
    have h := (mem_powersetCard.mp hV).2
    cases b
    · rw [← card_pos]
      simp only [O,Bool.false_eq_true,ite_false,card_compl,Fintype.card_fin,h]
      omega
    · rw [← card_pos]
      simpa only [O,ite_true,h]
  have hIc : (𝔼 U ∈ slice m k, 𝔼 x ∈ I U, c x^2) = S ∧
      (𝔼 U ∈ slice m k, (𝔼 x ∈ I U, c x)^2) ≤ S/K := by
    cases a
    · simpa only [I,K,Bool.false_eq_true,ite_false,S,div_div,mul_comm (m : ℝ)] using
        curvature_complement_cell_budget hkm c hc
    · simpa only [I,K,ite_true,S,div_div,mul_comm (m : ℝ)] using
        curvature_cell_mean_budget hk hkm.le c hc
  have hOd : (𝔼 V ∈ slice n l, 𝔼 y ∈ O V, d y^2) = T ∧
      (𝔼 V ∈ slice n l, (𝔼 y ∈ O V, d y)^2) ≤ T/L := by
    cases b
    · simpa only [O,L,Bool.false_eq_true,ite_false,T,div_div,mul_comm (n : ℝ)] using
        curvature_complement_cell_budget hln d hd
    · simpa only [O,L,ite_true,T,div_div,mul_comm (n : ℝ)] using
        curvature_cell_mean_budget hl hln.le d hd
  constructor
  · calc
      _ ≤ 𝔼 U ∈ slice m k, 𝔼 V ∈ slice n l,
          (|𝔼 x ∈ I U, c x|+|𝔼 y ∈ O V, d y|)/P := by
        apply expect_le_expect
        intro U hU
        apply expect_le_expect
        intro V hV
        rw [(curvature_label_increment (I U) (O V) (hI U hU) (hO V hV) c d P).1,
          abs_div,abs_of_pos hP]
        exact div_le_div_of_nonneg_right (abs_sub _ _) hP.le
      _ = ((𝔼 U ∈ slice m k, |𝔼 x ∈ I U, c x|)+(𝔼 V ∈ slice n l, |𝔼 y ∈ O V, d y|))/P := by
        simp only [← expect_div,expect_add_distrib,expect_const hSn,expect_const hTn]
      _ ≤ _ := by
        have hmi : (𝔼 U ∈ slice m k, |𝔼 x ∈ I U, c x|) ≤ Real.sqrt (S/K) := by
          have H := expect_mul_sq_le_sq_mul_sq (slice m k) (fun U => |𝔼 x ∈ I U, c x|) (fun _ => 1)
          simp only [mul_one,one_pow,sq_abs,expect_const hSn] at H
          apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _)
          have hzero : 0 ≤ S/K := (expect_nonneg (fun _ _ => sq_nonneg _)).trans hIc.2
          rw [Real.sq_sqrt hzero]
          exact H.trans hIc.2
        have hmo : (𝔼 V ∈ slice n l, |𝔼 y ∈ O V, d y|) ≤ Real.sqrt (T/L) := by
          have H := expect_mul_sq_le_sq_mul_sq (slice n l) (fun V => |𝔼 y ∈ O V, d y|) (fun _ => 1)
          simp only [mul_one,one_pow,sq_abs,expect_const hTn] at H
          apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _)
          have hzero : 0 ≤ T/L := (expect_nonneg (fun _ _ => sq_nonneg _)).trans hOd.2
          rw [Real.sq_sqrt hzero]
          exact H.trans hOd.2
        exact div_le_div_of_nonneg_right (add_le_add hmi hmo) hP.le
  · calc
      _ ≤ 𝔼 U ∈ slice m k, 𝔼 V ∈ slice n l,
          2*((𝔼 x ∈ I U, c x^2)+(𝔼 y ∈ O V, d y^2))/P^2 :=
        expect_le_expect fun U hU => expect_le_expect fun V hV =>
          (curvature_label_increment (I U) (O V) (hI U hU) (hO V hV) c d P).2
      _ = _ := by
        simp only [← expect_div,← mul_expect,expect_add_distrib,expect_const hSn,expect_const hTn,hIc.1,hOd.1]

end WindowTree

namespace WindowTree

private theorem score_rank_pair_coordinates {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (U : Row b.m) (V : Row b.N) :
    score c (rankPairRow b hm (U,V)) =
      score (fun x => c (rankPairInside b hm x)) U+
        score (fun x => c (rankPairOutside b hm x)) V := by
  have hD : Disjoint (U.map (rankPairInside b hm)) (V.map (rankPairOutside b hm)) := by
    apply disjoint_compl_right.mono
    · intro x hx
      obtain ⟨z,_,rfl⟩ := mem_map.mp hx
      exact orderEmbOfFin_mem _ _ _
    · intro x hx
      obtain ⟨z,_,rfl⟩ := mem_map.mp hx
      exact orderEmbOfFin_mem _ _ _
  simp only [score,rankPairRow,Prod.fst,Prod.snd,sum_union hD,sum_map]

/-- The backward exchange has the actual inside-row and outside-
complement conditional means and second moments. -/
theorem curvature_actual_chain_score_backward {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (i : ℤ) (hI₀ : 0 < (b.K : ℤ)+i) (hI : (b.K : ℤ)+i < b.m)
    (hO₀ : 0 < (b.g : ℤ)-i) (hO : (b.g : ℤ)-i < b.N)
    (c : Fin a.n → ℝ) (P : ℝ) (hP : 0 < P)
    (hc : ∑ x, c (rankPairInside b hm x) = 0) (hd : ∑ y, c (rankPairOutside b hm y) = 0) :
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.g : ℤ)-i).toNat
    let S := (∑ x, (c (rankPairInside b hm x))^2)/(b.m : ℝ)
    let T := (∑ y, (c (rankPairOutside b hm y))^2)/(b.N : ℝ)
    let v (X : Row a.n) := score c X/P
    let Δ (o : ChainOrders b) := v ((chainOfOrders o).row (i-1))-v ((chainOfOrders o).row i)
    (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1) Δ (backwardChainHistory i) o|) ≤
      (Real.sqrt (S/k)+Real.sqrt (T/(b.N-l : ℕ)))/P ∧
      (𝔼 o : ChainOrders b, (Δ o)^2) ≤ 2*(S+T)/P^2 := by
  classical
  intro k l S T v Δ
  let C (x : Fin b.m) := -c (rankPairInside b hm x)
  let D (y : Fin b.N) := -c (rankPairOutside b hm y)
  have hC : ∑ x,C x = 0 := by simp only [C,sum_neg_distrib,hc,neg_zero]
  have hD : ∑ y,D y = 0 := by simp only [D,sum_neg_distrib,hd,neg_zero]
  have hk : 0 < k := by dsimp only [k]; omega
  have hkm : k < b.m := by dsimp only [k]; omega
  have hl : 0 < l := by dsimp only [l]; omega
  have hln : l < b.N := by dsimp only [l]; omega
  let H (o : ChainOrders b) := univ.filter (fun p => backwardChainHistory i p = backwardChainHistory i o)
  let U (o : ChainOrders b) := orderedPrefix o.1 k
  let V (o : ChainOrders b) := orderedPrefix o.2 l
  let A (t : ℝ → ℝ) (X : Row b.m) (Y : Row b.N) :=
    𝔼 x ∈ X, 𝔼 y ∈ Yᶜ, t ((C x-D y)/P)
  have hpoint (t : ℝ → ℝ) (o : ChainOrders b) :
      finiteHistoryAverage (fun _ => 1) (fun p => t (Δ p)) (backwardChainHistory i) o =
        A t (U o) (V o) := by
    have hFin (T : ChainOrders b → ℝ) :
        finiteHistoryAverage (fun _ => 1) T (backwardChainHistory i) o = 𝔼 p ∈ H o, T p := by
      rw [history_average_eq_expect]
      apply expect_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [H,mem_filter,mem_univ,true_and]
    rw [hFin]
    have hMeas (p : ChainOrders b) (hp : p ∈ H o) :
        (chainOfOrders p).row i = (chainOfOrders o).row i :=
      backward_chain_history_row hm i hkm.le (mem_filter.mp hp).2
    rw [expect_congr rfl (g := fun p => t (v ((chainOfOrders p).row (i-1))-v ((chainOfOrders o).row i)))
      (fun p hp => by dsimp only [Δ]; rw [hMeas p hp])]
    have hTr := chain_backward_history_transition hm i hI₀ hI.le hO₀.le hO o
      (fun X => t (v X-v ((chainOfOrders o).row i)))
    have hFlt : H o = univ.filter (fun p : ChainOrders b => backwardChainHistory i p = backwardChainHistory i o) := by
      ext p
      simp only [H,mem_filter,mem_univ,true_and]
    rw [hFlt]
    rw [hTr]
    simp only [A]
    refine expect_congr rfl fun x hx => expect_congr rfl fun y hy => ?_
    have hY : y ∉ V o := mem_compl.mp hy
    rw [chain_row_as_rank_pair hm o i]
    simp only [v,score_rank_pair_coordinates,show ((b.K : ℤ)+i).toNat = k from rfl,
      show ((b.g : ℤ)-i).toNat = l from rfl]
    dsimp only [score]
    rw [sum_erase_eq_sub hx,sum_insert hY]
    congr 1
    dsimp only [C,D,U,V] at *
    rw [← sub_div]
    congr 1
    ring
  have hAU (Q : Row b.m → Row b.N → ℝ) :
      (𝔼 o : ChainOrders b, Q (U o) (V o)) =
        𝔼 X ∈ slice b.m k, 𝔼 Y ∈ slice b.N l, Q X Y := by
    dsimp only [ChainOrders,U,V]
    rw [← univ_product_univ,expect_product]
    simp_rw [uniform_order_prefix hln.le]
    exact uniform_order_prefix hkm.le (fun X => 𝔼 Y ∈ slice b.N l, Q X Y)
  have hb := curvature_rank_cell_score_budget hk hkm hl hln C D hC hD P hP true false
  simp only [C,D,neg_sq,ite_true,Bool.false_eq_true,ite_false] at hb
  constructor
  · have he (o : ChainOrders b) :
        finiteHistoryAverage (fun _ => 1) Δ (backwardChainHistory i) o = A id (U o) (V o) :=
          hpoint id o
    simp only [he]
    rw [hAU (fun X Y => |A id X Y|)]
    simpa only [A,S,T,id_eq,C,D] using hb.1
  · rw [← history_avg_expect (fun o : ChainOrders b => (Δ o)^2) (backwardChainHistory i)]
    simp only [hpoint (fun t => t^2)]
    rw [hAU (A (fun t => t^2))]
    simpa only [A,S,T,C,D] using hb.2

/-- The forward exchange has the actual inside-complement and outside-row conditional means and second moments. -/
theorem curvature_actual_chain_score_forward {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (i : ℤ) (hI₀ : 0 < (b.K : ℤ)+i) (hI : (b.K : ℤ)+i < b.m)
    (hO₀ : 0 < (b.g : ℤ)-i) (hO : (b.g : ℤ)-i < b.N)
    (c : Fin a.n → ℝ) (P : ℝ) (hP : 0 < P)
    (hc : ∑ x, c (rankPairInside b hm x) = 0) (hd : ∑ y, c (rankPairOutside b hm y) = 0) :
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.g : ℤ)-i).toNat
    let S := (∑ x, (c (rankPairInside b hm x))^2)/(b.m : ℝ)
    let T := (∑ y, (c (rankPairOutside b hm y))^2)/(b.N : ℝ)
    let v (X : Row a.n) := score c X/P
    let Δ (o : ChainOrders b) := v ((chainOfOrders o).row (i+1))-v ((chainOfOrders o).row i)
    (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1) Δ (forwardChainHistory i) o|) ≤
      (Real.sqrt (S/(b.m-k : ℕ))+Real.sqrt (T/l))/P ∧
      (𝔼 o : ChainOrders b, (Δ o)^2) ≤ 2*(S+T)/P^2 := by
  classical
  intro k l S T v Δ
  let C (x : Fin b.m) := c (rankPairInside b hm x)
  let D (y : Fin b.N) := c (rankPairOutside b hm y)
  have hC : ∑ x,C x = 0 := by simp only [C,hc]
  have hD : ∑ y,D y = 0 := by simp only [D,hd]
  have hk : 0 < k := by dsimp only [k]; omega
  have hkm : k < b.m := by dsimp only [k]; omega
  have hl : 0 < l := by dsimp only [l]; omega
  have hln : l < b.N := by dsimp only [l]; omega
  let H (o : ChainOrders b) := univ.filter (fun p => forwardChainHistory i p = forwardChainHistory i o)
  let U (o : ChainOrders b) := orderedPrefix o.1 k
  let V (o : ChainOrders b) := orderedPrefix o.2 l
  let A (t : ℝ → ℝ) (X : Row b.m) (Y : Row b.N) :=
    𝔼 x ∈ Xᶜ, 𝔼 y ∈ Y, t ((C x-D y)/P)
  have hpoint (t : ℝ → ℝ) (o : ChainOrders b) :
      finiteHistoryAverage (fun _ => 1) (fun p => t (Δ p)) (forwardChainHistory i) o =
        A t (U o) (V o) := by
    have hFin (T : ChainOrders b → ℝ) :
        finiteHistoryAverage (fun _ => 1) T (forwardChainHistory i) o = 𝔼 p ∈ H o, T p := by
      rw [history_average_eq_expect]
      apply expect_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [H,mem_filter,mem_univ,true_and]
    rw [hFin]
    have hMeas (p : ChainOrders b) (hp : p ∈ H o) :
        (chainOfOrders p).row i = (chainOfOrders o).row i :=
      forward_chain_history_row hm i hln.le (mem_filter.mp hp).2
    rw [expect_congr rfl (g := fun p => t (v ((chainOfOrders p).row (i+1))-v ((chainOfOrders o).row i)))
      (fun p hp => by dsimp only [Δ]; rw [hMeas p hp])]
    have hTr := chain_forward_history_transition hm i hI₀.le hI hO₀ hO.le o
      (fun X => t (v X-v ((chainOfOrders o).row i)))
    have hFlt : H o = univ.filter (fun p : ChainOrders b => forwardChainHistory i p = forwardChainHistory i o) := by
      ext p
      simp only [H,mem_filter,mem_univ,true_and]
    rw [hFlt]
    rw [hTr]
    simp only [A]
    refine expect_congr rfl fun x hx => expect_congr rfl fun y hy => ?_
    have hX : x ∉ U o := mem_compl.mp hx
    rw [chain_row_as_rank_pair hm o i]
    simp only [v,score_rank_pair_coordinates,show ((b.K : ℤ)+i).toNat = k from rfl,
      show ((b.g : ℤ)-i).toNat = l from rfl]
    dsimp only [score]
    rw [sum_insert hX,sum_erase_eq_sub hy]
    congr 1
    dsimp only [C,D,U,V] at *
    rw [← sub_div]
    congr 1
    ring
  have hAU (Q : Row b.m → Row b.N → ℝ) :
      (𝔼 o : ChainOrders b, Q (U o) (V o)) =
        𝔼 X ∈ slice b.m k, 𝔼 Y ∈ slice b.N l, Q X Y := by
    dsimp only [ChainOrders,U,V]
    rw [← univ_product_univ,expect_product]
    simp_rw [uniform_order_prefix hln.le]
    exact uniform_order_prefix hkm.le (fun X => 𝔼 Y ∈ slice b.N l, Q X Y)
  have hb := curvature_rank_cell_score_budget hk hkm hl hln C D hC hD P hP false true
  simp only [C,D,ite_true,Bool.false_eq_true,ite_false] at hb
  constructor
  · have he (o : ChainOrders b) :
        finiteHistoryAverage (fun _ => 1) Δ (forwardChainHistory i) o = A id (U o) (V o) :=
          hpoint id o
    simp only [he]
    rw [hAU (fun X Y => |A id X Y|)]
    simpa only [A,S,T,id_eq,C,D] using hb.1
  · rw [← history_avg_expect (fun o : ChainOrders b => (Δ o)^2) (forwardChainHistory i)]
    simp only [hpoint (fun t => t^2)]
    rw [hAU (A (fun t => t^2))]
    simpa only [A,S,T,C,D] using hb.2

end WindowTree
