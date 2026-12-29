module

public import GeneralPosition.Sparse
public import GeneralPosition.BasicBounds

@[expose] public section

open Finset
namespace Cascade.Failure
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)

def ones := univ.filter fun i => f.rank i = 1

theorem ones_path (hn : 2 * transverse f.X f.x ≤ f.ones.card)
    (h : ℕ) (P : Finset (Fin r)) (D : Finset (Point d)) (i : Fin r)
    (hp : P.card ≤ h) (hd : D ⊆ f.pool) (hc : D.card ≤ 2*h)
    (hi : i ∉ P) (hr : f.rank i = 1) (hu : f.Unblocked D i) :
    let m := transverse f.X f.x
    let t := (f.release P D i).card
    m+1 ≤ t + 3*h ∧ (h = 0 → False) := by
  classical
  let m := transverse f.X f.x
  let t := (f.release P D i).card
  have hm : 5 ≤ m := f.transverse_ge_five
  have hpool : m+1 ≤ (f.pool \ D).card + 2*h := by
    rw [card_sdiff_of_subset hd,
      show f.pool.card = f.U.ncard from (Set.ncard_eq_toFinset_card _ f.finite).symm]
    have h : m+1 ≤ f.U.ncard := f.pool_min
    omega
  by_cases hsmall : m ≤ 3*h+2
  · have hh := (f.path_common P D i hi hd hu).trans (min_le_left _ _)
    rw [hr] at hh
    change _ ≤ t*(t-1) at hh
    refine ⟨?_,by omega⟩
    change m+1 ≤ t + 3*h
    by_contra! hlt
    have ht : t ≤ 2 := by omega
    have := Nat.mul_le_mul ht (show t-1 ≤ 1 by omega)
    have hpos : 2 ≤ (f.pool \ D).card := by
      obtain ⟨A,ha,hA⟩ := hu
      have hsize := hA.1
      rw [(f.row i).supp.rank,f.coe_support] at hsize
      unfold rank at hr
      have := card_le_card ha
      omega
    have ht' : 2 ≤ t := by
      by_contra! h
      rw [show t-1 = 0 by omega,mul_zero] at hh
      omega
    omega
  obtain ⟨A,ha,hA⟩ := hu
  have hsize := hA.1
  rw [(f.row i).supp.rank,f.coe_support] at hsize
  change A.card = f.rank i + 1 at hsize
  let D' := D ∪ A
  let P' := insert i P
  have hp' : P'.card ≤ h+1 := (card_insert_le _ _).trans (by omega)
  have hd' : D' ⊆ f.pool := union_subset hd (ha.trans sdiff_subset)
  have hc' : D'.card ≤ 2*(h+1) := (card_union_le _ _).trans (by omega)
  let K := f.ones.filter fun j => ¬ f.Unblocked D' j
  have hk : K.card < 2*(h+1) := by
    apply f.sparse D' 1 _ (by omega) hc' (by change _ ≤ m; omega) (by change _ ≤ m; omega)
    intro j hj
    obtain ⟨ho,hb⟩ := mem_filter.mp hj
    exact ⟨(mem_filter.mp ho).2.le,hb⟩
  let J := f.ones \ (P' ∪ K)
  have hj (j) (hj : j ∈ J) : j ∉ P' ∧ f.rank j = 1 ∧ f.Unblocked D' j := by
    obtain ⟨ho,hn⟩ := mem_sdiff.mp hj
    exact ⟨fun h => hn (mem_union_left _ h),(mem_filter.mp ho).2,
      by_contra fun h => hn (mem_union_right _ (mem_filter.mpr ⟨ho,h⟩))⟩
  have hjc : 2*m ≤ J.card + 3*h + 2 := by
    have hsub : f.ones ⊆ J ∪ (P' ∪ K) := by
      intro j h
      by_cases h' : j ∈ P' ∪ K
      · exact mem_union_right _ h'
      exact mem_union_left _ (mem_sdiff.mpr ⟨h,h'⟩)
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    have := card_union_le P' K
    change 2*m ≤ _ at hn
    omega
  let z := m-3*h
  have hrel : J.card * (z-2) ≤ ∑ j ∈ J, (f.release P' D' j).card := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hmem
    obtain ⟨hjp,hjr,hju⟩ := hj j hmem
    have he := (ones_path hn (h+1) P' D' j hp' hd' hc' hjp hjr hju).1
    change m+1 ≤ _ at he
    omega
  have hs := f.path_step P D i hi hd ha hA J (by
    intro j hj'
    obtain ⟨hjp,hjr,_⟩ := hj j hj'
    exact ⟨fun he => hjp (he ▸ mem_insert_self ..),by omega⟩)
  dsimp only at hs
  rw [hr,one_mul] at hs
  have hlt : z*(z-1) < (f.pool \ D).card + ∑ j ∈ J, (f.release P' D' j).card := by
    have hz : 3 ≤ z := by omega
    have he := Nat.mul_le_mul_right (z-2) (show 2*z-2 ≤ J.card by omega)
    have hx : (2*z-2)*(z-2) + 6*z = 2*(z*z)+4 := by
      have h1 : z-2+2=z := by omega
      have h2 : 2*z-2+2=2*z := by omega
      nlinarith only [h1,h2]
    rw [Nat.mul_sub_one]
    have hsq : 4*z ≤ z*z + 4 := by nlinarith only [show z-2+2 = z by omega]
    have hmz := Nat.mul_le_mul_left z (show 1 ≤ z by omega)
    rw [mul_one] at hmz
    omega
  refine ⟨?_,?_⟩
  · have hle : z*(z-1) < t*(t-1) := hlt.trans_le (hs.trans (min_le_left _ _))
    change m+1 ≤ t+3*h
    by_contra! hn
    have htz : t ≤ z := by omega
    exact hle.not_ge (Nat.mul_le_mul htz (Nat.sub_le_sub_right htz _))
  intro h0
  have hle : z*(z-1) < (m-1)*(m-1+1) := hlt.trans_le (hs.trans (min_le_right _ _))
  rw [show z = m by omega,show m-1+1=m by omega,mul_comm] at hle
  exact (lt_irrefl _ hle)
termination_by transverse f.X f.x - h
decreasing_by unfold m at *; omega

theorem ones_lt : f.ones.card < 2 * transverse f.X f.x := by
  by_contra! hn
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < f.ones.card from
    by have := f.transverse_ge_two; omega)
  exact (f.ones_path hn 0 ∅ ∅ i (by simp) (by simp) (by simp) (by simp)
    (mem_filter.mp hi).2 (f.unblocked i)).2 rfl

theorem rank_two_exists : ∃ i, 2 ≤ f.rank i := by
  by_contra! h
  have he : (∑ i, rowRank (f.A i)) = f.ones.card := by
    unfold ones
    rw [← Nat.cast_id (univ.filter fun i => f.rank i = 1).card,← sum_boole (R := ℕ)]
    apply sum_congr rfl
    intro i _
    change f.rank i = _
    specialize h i
    split <;> omega
  have := f.ones_lt
  have := f.double
  omega

theorem transverse_ge_eleven : 11 ≤ transverse f.X f.x := by
  obtain ⟨i,hi⟩ := f.rank_two_exists
  have hh := f.certified_start.2 i
  unfold rank at hi
  have := Nat.mul_le_mul hi (show 3 ≤ rowRank (f.A i)+1 by omega)
  omega

end
end Cascade.Failure
