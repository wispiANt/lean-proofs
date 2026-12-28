module

public import Joined.Tree.CurvatureAmbientTrial
public import Joined.Tree.CurvatureTrialSplitLaws

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

theorem curvature_ambient_row_is_chain {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (p : ChainOrders b) (i : ℤ) :
    curvatureAmbientRow hm p i 0 0 = (chainOfOrders p).row i := by
  rw [curvatureAmbientRow,chain_row_as_rank_pair hm]
  have hp {n : ℕ} (q : Equiv.Perm (Fin n)) (k : ℕ) :
      q • curvatureAmbientInterval n 0 k = orderedPrefix q k := by
    ext x
    simp only [curvatureAmbientInterval,orderInterval,map_refl,zero_le,true_and,zero_add,
      ← image_smul,mem_image,mem_filter,mem_univ,orderedPrefix]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨q.symm x,hx,q.apply_symm_apply x⟩
  rw [hp,hp]

/-- At the ordinary split, the tested aggregate is exactly the
union of the two independent disjoint reads. -/
theorem curvature_ordinary_aggregate_read {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (o : ChainOrders b) (i j : ℤ)
    (hi : 0 ≤ (b.K : ℤ)+i) (hj : 0 ≤ (b.K : ℤ)+j)
    (hi' : 0 ≤ (b.g : ℤ)-i) (hj' : 0 ≤ (b.g : ℤ)-j)
    (hI : 2*(b.K : ℤ)+(i+j) ≤ b.m) (hO : 2*(b.g : ℤ)-(i+j) ≤ b.N)
    (c : Fin a.n → ℝ) :
    let A := curvatureAmbientRow hm o i 0 0
    let B := curvatureAmbientRow hm o j ((b.K : ℤ)+i).toNat ((b.g : ℤ)-i).toNat
    score c (curvatureAmbientAggregate hm o (i+j)) = score c A+score c B := by
  intro A B
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.g : ℤ)-i).toNat
  let u := ((b.K : ℤ)+j).toNat
  let v := ((b.g : ℤ)-j).toNat
  have heI : (2*(b.K : ℤ)+(i+j)).toNat = k+u := by omega
  have heO : (2*(b.g : ℤ)-(i+j)).toNat = l+v := by omega
  obtain ⟨_,_,hdI,hU⟩ := curvature_ambient_disjoint_split (show k+u ≤ b.m by omega)
  obtain ⟨_,_,hdO,hV⟩ := curvature_ambient_disjoint_split (show l+v ≤ b.N by omega)
  have hIS : Disjoint (o.1 • curvatureAmbientInterval b.m 0 k) (o.1 • curvatureAmbientInterval b.m k u) := by
    rwa [disjoint_iff_inter_eq_empty,← smul_finset_inter,smul_finset_eq_empty,← disjoint_iff_inter_eq_empty]
  have hOS : Disjoint (o.2 • curvatureAmbientInterval b.N 0 l) (o.2 • curvatureAmbientInterval b.N l v) := by
    rwa [disjoint_iff_inter_eq_empty,← smul_finset_inter,smul_finset_eq_empty,← disjoint_iff_inter_eq_empty]
  have hU' := congrArg (fun s : Row b.m => o.1 • s) hU
  have hV' := congrArg (fun s : Row b.N => o.2 • s) hV
  simp only [smul_finset_union,curvatureAmbientInterval] at hU' hV'
  simp only [A,B,curvatureAmbientRow,curvatureAmbientAggregate,curvatureAggregatePositions,
    heI,heO,curvatureAmbientInterval,← hU',← hV',curvature_score_rank_pair]
  simp only [curvatureAmbientInterval] at hIS hOS
  rw [sum_union hIS,sum_union hOS]
  ring

set_option maxHeartbeats 800000 in
/-- Score identity at the adjacent split, before averaging the
shared inside label and the unused outside label. -/
theorem curvature_adjacent_aggregate_read {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (o : ChainOrders b) (i j : ℤ)
    (hi : 0 < (b.K : ℤ)+i) (hj : 0 < (b.K : ℤ)+j)
    (hi' : 0 ≤ (b.g : ℤ)-i) (hj' : 0 ≤ (b.g : ℤ)-j)
    (hI : 2*(b.K : ℤ)+(i+j-1) ≤ b.m) (hO : 2*(b.g : ℤ)-(i+j-1) ≤ b.N)
    (c : Fin a.n → ℝ) :
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.g : ℤ)-i).toNat
    let s : Fin b.m := ⟨k-1,by omega⟩
    let t : Fin b.N := ⟨l,by omega⟩
    let A := curvatureAmbientRow hm o i 0 0
    let B := curvatureAmbientRow hm o j ((b.K : ℤ)+(i-1)).toNat ((b.g : ℤ)-(i-1)).toNat
    score c (curvatureAmbientAggregate hm o (i+j-1)) =
      score c A+score c B+
      (c (rankPairOutside b hm (o.2 t))-c (rankPairInside b hm (o.1 s))) := by
  intro k l s t A B
  let u := ((b.K : ℤ)+j).toNat
  let v := ((b.g : ℤ)-j).toNat
  have heI : (2*(b.K : ℤ)+(i+j-1)).toNat = k-1+u := by dsimp only [k,u]; omega
  have heO : (2*(b.g : ℤ)-(i+j-1)).toNat = l+1+v := by dsimp only [l,v]; omega
  have hk₀ : 0 < k := by dsimp only [k]; omega
  have hu₀ : 0 < u := by dsimp only [u]; omega
  have hiI : k-1+u ≤ b.m := by omega
  have hiO : l+1+v ≤ b.N := by omega
  have hzI : ((b.K : ℤ)+(i-1)).toNat = k-1 := by dsimp only [k]; omega
  have hzO : ((b.g : ℤ)-(i-1)).toNat = l+1 := by dsimp only [l]; omega
  obtain ⟨_,_,hdI,hU⟩ := curvature_ambient_inside_overlap hk₀ hu₀ hiI
  obtain ⟨_,_,hdO,ht,hV⟩ := curvature_ambient_outside_gap hiO
  let P := curvatureAmbientInterval b.m 0 k
  let Q := curvatureAmbientInterval b.N 0 l
  let X := curvatureAmbientInterval b.m (k-1) u
  let Y := curvatureAmbientInterval b.N (l+1) v
  have hIS : (o.1 • P) ∩ (o.1 • X) = {o.1 s} := by
    rw [← smul_finset_inter,show P ∩ X = {s} from hdI]
    change ({s} : Row b.m).image o.1 = _
    rw [image_singleton]
  have hOS : Disjoint (o.2 • Q) (o.2 • Y) := by
    rwa [disjoint_iff_inter_eq_empty,← smul_finset_inter,smul_finset_eq_empty,← disjoint_iff_inter_eq_empty]
  have ht' : o.2 t ∉ o.2 • Q ∪ o.2 • Y := by
    rw [← smul_finset_union]
    exact fun h => ht ((smul_mem_smul_finset_iff (a := o.2)).mp h)
  have hU' := congrArg (fun r : Row b.m => o.1 • r) hU
  have hV' := congrArg (fun r : Row b.N => o.2 • r) hV
  simp only [smul_finset_union,smul_finset_insert,curvatureAmbientInterval] at hU' hV'
  simp only [A,B,curvatureAmbientRow,curvatureAmbientAggregate,curvatureAggregatePositions,
    heI,heO,hzI,hzO,curvatureAmbientInterval,← hU',← hV']
  exact curvature_adjacent_aggregate_score hm c hIS hOS ht'

end WindowTree
