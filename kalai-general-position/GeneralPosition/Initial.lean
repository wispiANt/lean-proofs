module

public import GeneralPosition.Systems

@[expose] public section

open Finset
namespace Cascade.Failure
noncomputable section
variable {d r k : ℕ} (f : Failure d r k) (J : Finset (Fin r))

def ground := f.pool ∪ J.biUnion f.support

theorem ground_sub : f.ground J ⊆ f.X := by
  apply union_subset
  · intro y hy
    exact (f.unused (by simpa [pool] using hy)).1
  exact biUnion_subset.mpr fun i _ => (f.row i).sub

theorem ground_out {j : Fin r} (hj : j ∉ J) :
    Disjoint (f.ground J) (f.support j) := by
  apply disjoint_left.mpr
  intro y hy hyj
  rcases mem_union.mp hy with h|h
  · exact f.pool_free h j (by rw [← coe_support];exact hyj)
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (f.support_separate i (show i ≠ j by rintro rfl;contradiction)) hy hyj

theorem ground_size :
    (f.ground J).card + (∑ i ∈ J, (f.rank i+1)) = f.U.ncard + J.card * (d+2) := by
  have hd : Disjoint f.pool (J.biUnion f.support) := by
    apply disjoint_left.mpr
    intro y hy hj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact f.pool_free hy i (by rw [← coe_support];exact hi)
  have he : (J : Set (Fin r)).PairwiseDisjoint f.support :=
    fun i _ _ _ hn => f.support_separate i hn
  rw [ground,card_union_of_disjoint hd,card_biUnion he,add_assoc,← sum_add_distrib,
    show f.pool.card = f.U.ncard from (Set.ncard_eq_toFinset_card _ f.finite).symm,
    ← smul_eq_mul,← sum_const]
  congr 1
  apply sum_congr rfl
  intro i _
  have hh := (f.row i).size
  rw [f.coe_support] at hh
  unfold rank
  omega

theorem ground_floor {c : ℕ} (hc : c ≤ d+1) (hr : ∀ i ∈ J, c ≤ f.rank i) :
    f.Floor J (f.ground J) c := by
  classical
  intro B hb hs i hi
  let C := fun j => if j ∈ J then (B j : Set (Point d)) else f.A j
  have hp : Packing f.X f.x C := by
    constructor
    · intro j
      by_cases h : j ∈ J
      · simpa [C,h] using coe_subset.mpr ((hb.sub j h).trans (f.ground_sub J))
      simpa [C,h] using f.pack.sub j
    · intro a b hn
      simp only [Function.onFun,C]
      by_cases ha : a ∈ J <;> by_cases hb' : b ∈ J
      · simpa [ha,hb'] using Finset.disjoint_coe.mpr (hb.sep ha hb' hn)
      · rw [ite_eq_left ha,ite_eq_right hb',← coe_support]
        exact disjoint_coe.mpr ((f.ground_out J hb').mono_left (hb.sub a ha))
      · rw [ite_eq_right ha,ite_eq_left hb',← coe_support]
        exact disjoint_coe.mpr ((f.ground_out J ha).mono_left (hb.sub b hb')).symm
      simpa [ha,hb',Function.onFun] using f.pack.disj hn
    intro j
    by_cases h : j ∈ J
    · simpa [C,h] using hs j h
    simpa [C,h] using f.pack.supp j
  have hh := replacement_bound (f.best _ hp) J (d+1-c) (by intro j hj; simp [C,hj])
    (by
      intro j hj
      have ht := (f.row j).size
      rw [f.coe_support,← Set.ncard_coe_finset,f.coe_support] at ht
      have := hr j hj
      unfold rank at this
      omega) i hi
  rw [show C i = (B i : Set _) from ite_eq_left hi] at hh
  unfold rowRank
  omega

theorem initial (h : ∑ i ∈ J, (f.rank i+1) ≤ transverse f.X f.x+1) :
    ∃ L, f.Lists J (f.ground J) L ∧
      (spare J (f.ground J) L).card + (∑ i ∈ J, (f.rank i+1)) = f.U.ncard := by
  classical
  obtain ⟨A,ha,hd⟩ := f.anchors J h
  let e := Function.Embedding.subtype (· ∈ f.U)
  let L := fun i => if hi : i ∈ J then f.support i ∪ (A ⟨i,hi⟩).map e else ∅
  have hu (a : ↥J) : (A a).map e ⊆ f.pool := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_map.mp hy
    change u.val ∈ f.pool
    simp [pool]
  have hh : f.Lists J (f.ground J) L := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i hi
      rw [show L i = _ from dite_eq_left hi]
      exact union_subset ((subset_biUnion_of_mem f.support hi).trans subset_union_right)
        ((hu _).trans subset_union_left)
    · intro i hi j hj hn
      change Disjoint (L i) (L j)
      simp only [L,dite_eq_left (show i ∈ J from hi),dite_eq_left (show j ∈ J from hj)]
      have hp (i) : Disjoint f.pool (f.support i) :=
        disjoint_left.mpr fun y hy h => f.pool_free hy i (by rw [← coe_support];exact h)
      refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr
        ⟨f.support_separate i hn,(hp i).symm.mono_right (hu _)⟩,
        disjoint_union_right.mpr ⟨(hp j).mono_left (hu _),?_⟩⟩
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
      obtain ⟨v,hv,he⟩ := mem_map.mp hy'
      exact disjoint_left.mp (hd (show (⟨i,hi⟩ : ↥J) ≠ ⟨j,hj⟩ from
        fun h => hn (congrArg Subtype.val h))) hu (e.injective he ▸ hv)
    intro i hi
    obtain ⟨E⟩ := (f.row i).change_exists ((hu ⟨i,hi⟩).trans (f.available_pool i))
      (f.input_of_circuit i (ha ⟨i,hi⟩))
    exact ⟨_,by rw [show L i = _ from dite_eq_left hi]; exact E.edge⟩
  exact ⟨L,hh,by have := hh.spare_card; have := f.ground_size J; omega⟩

end
end Cascade.Failure
