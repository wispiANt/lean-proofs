module

public import Joined.TripleInsideSplit
public import Joined.TripleOutsideSplit

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def triplePartitionTest {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ)
    (f g : ℤ → Finset α → Finset β → Bool) (z : ℤ) (X : Finset α) (U : Finset β) : Bool :=
  @decide (TrialPartition A C B D l h z f g X U) (Classical.propDecidable _)

theorem triple_partition_rank {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (ha : 0 ≤ (A.card:ℤ)+l) (hc : 0 ≤ (C.card:ℤ)+l)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (f g : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f)
    (hg : TrialRankTest l h C D g) :
    TrialRankTest (l+l) (h+h) (A ∪ C) (B ∪ D) (triplePartitionTest A C B D l h f g) := by
  classical
  have hL := left_mem_Icc.mpr (hl.trans hh)
  constructor
  · intro R S hr hs
    rw [card_union_of_disjoint hac,Nat.cast_add] at hr
    rw [card_union_of_disjoint hbd,Nat.cast_add] at hs
    obtain ⟨X,Y,hxy,he,_,_,hx,hy⟩ := triple_outside_split R ∅ ∅ (by simp) (by simp)
      (A.card+l) (C.card+l) (by simpa using ha) (by simpa using hc) (by omega)
    obtain ⟨U,V,huv,he',_,_,hu,hv⟩ := triple_outside_split S ∅ ∅ (by simp) (by simp)
      (B.card-l) (D.card-l) (by simp; omega) (by simp; omega) (by omega)
    exact decide_eq_true ⟨l,hL,l,hL,rfl,X,Y,U,V,hxy,huv,he,he',hx,hy,hu,hv,
      hf.1 X U hx hu,hg.1 Y V hy hv⟩
  intro z hz w hw hzw R R' S S' hr hs hR _ hS _ ht
  rw [card_union_of_disjoint hac,Nat.cast_add] at hR
  rw [card_union_of_disjoint hbd,Nat.cast_add] at hS
  unfold triplePartitionTest at ht ⊢
  obtain ⟨i,hi,j,hj,he,X,Y,U,V,hxy,huv,rfl,rfl,hx,hy,hu,hv,hf',hg'⟩ := of_decide_eq_true ht
  obtain ⟨u,v,hlu,hui,hlv,hvj,hz',X',Y',hxy',he₁,hx',hy',hu',hv'⟩ :=
    triple_inside_split R X Y hxy hr A.card C.card l i j z ha hc
      (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 hx hy hR (mem_Icc.mp hz).1
  obtain ⟨U',V',huv',he₂,hU,hV,hU',hV'⟩ :=
    triple_outside_split S U V huv hs (B.card-u) (D.card-v) (by omega) (by omega) (by omega)
  have hui' := mem_Icc.mpr ⟨hlu,hui.trans (mem_Icc.mp hi).2⟩
  have hvj' := mem_Icc.mpr ⟨hlv,hvj.trans (mem_Icc.mp hj).2⟩
  refine decide_eq_true ⟨u,hui',v,hvj',hz',X',Y',U',V',hxy',huv',he₁,he₂,hx',hy',hU',hV',?_,?_⟩
  · rcases hu' with rfl|hsub
    · exact hf.1 _ _ hx' hU'
    · exact hf.2 _ hui' _ hi hui _ _ _ _ hsub hU hx' hx hU' hu hf'
  · rcases hv' with rfl|hsub
    · exact hg.1 _ _ hy' hV'
    · exact hg.2 _ hvj' _ hj hvj _ _ _ _ hsub hV hy' hy hV' hv hg'

end Window.Pairs
