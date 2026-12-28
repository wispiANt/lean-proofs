module

public import Joined.TripleExtendTest

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_partition_restrict {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A E : Finset α) (B F : Finset β) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (ha : 0 ≤ (A.card:ℤ)+(l+l)) (hf : 0 ≤ (F.card:ℤ)-h)
    (j k : ℤ → Finset α → Finset β → Bool)
    (hj : TrialRankTest (l+l) (h+h) A B j) (hk : TrialRankTest l h E F k)
    (z : ℤ) (hz : l+l+l ≤ z) (R : Finset α) (S : Finset β) :
    triplePartitionTest A E B F (l+l) (h+h) j (tripleExtend l h k) z R S = true ↔
    ∃ i ∈ Icc (l+l) (h+h), ∃ r ∈ Icc l h, i+r=z ∧
      ∃ (X Y : Finset α) (U V : Finset β), Disjoint X Y ∧ Disjoint U V ∧
      X ∪ Y = R ∧ U ∪ V = S ∧ (X.card:ℤ) = A.card+i ∧ (Y.card:ℤ) = E.card+r ∧
      (U.card:ℤ) = B.card-i ∧ (V.card:ℤ) = F.card-r ∧ j i X U = true ∧ k r Y V = true := by
  classical
  unfold triplePartitionTest
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,r,hr,rfl,X,Y,U,V,hxy,huv,rfl,rfl,hx,hy,hu,hv,hj',hk'⟩
    by_cases hr' : l < r
    · simp only [tripleExtend,hr'.not_ge,↓reduceIte] at hk'
      split at hk'
      next he => exact ⟨i,hi,r,mem_Icc.mpr ⟨hr'.le,he⟩,rfl,X,Y,U,V,hxy,huv,rfl,rfl,
        hx,hy,hu,hv,hj',hk'⟩
      next => contradiction
    have hei := mem_Icc.mp hi
    let t := i+r-l
    have ht : t ∈ Icc (l+l) (h+h) := mem_Icc.mpr (by unfold t; omega)
    have hti : t ≤ i := by unfold t; omega
    obtain ⟨X',hX,hX'⟩ := exists_subset_card_eq (s := X) (n := ((A.card:ℤ)+t).toNat) (by omega)
    obtain ⟨V',hV,hV'⟩ := exists_subset_card_eq (s := V) (n := ((F.card:ℤ)-l).toNat) (by omega)
    have hxsub := hX.trans (subset_union_left (s₂ := Y))
    have hvsub := hV.trans (subset_union_right (s₁ := U))
    have hsub : U ⊆ (U ∪ V) \ V' := fun x hx =>
      mem_sdiff.mpr ⟨mem_union_left _ hx,fun h => disjoint_left.mp huv hx (hV h)⟩
    have hxr : (X'.card:ℤ) = A.card+t := by rw [mem_Icc] at ht; omega
    have hvr : (V'.card:ℤ) = F.card-l := by omega
    have hyr : (((X ∪ Y) \ X').card:ℤ) = E.card+l := by
      rw [card_sdiff_of_subset hxsub,card_union_of_disjoint hxy]
      unfold t at *
      omega
    have hur : (((U ∪ V) \ V').card:ℤ) = B.card-t := by
      rw [card_sdiff_of_subset hvsub,card_union_of_disjoint huv]
      unfold t at *
      omega
    exact ⟨t,ht,l,left_mem_Icc.mpr (hl.trans hh),by unfold t; omega,X',_,_,V',disjoint_sdiff_self_right,
      disjoint_sdiff_self_left,union_sdiff_of_subset hxsub,sdiff_union_of_subset hvsub,hxr,hyr,hur,hvr,
      hj.2 _ ht i hi hti _ _ _ _ hX hsub hxr hx hur hu hj',hk.1 _ _ hyr hvr⟩
  · rintro ⟨i,hi,r,hr,rfl,X,Y,U,V,hxy,huv,rfl,rfl,hx,hy,hu,hv,hj',hk'⟩
    rw [mem_Icc] at hr
    refine ⟨i,hi,r,mem_Icc.mpr (by omega),rfl,X,Y,U,V,hxy,huv,rfl,rfl,hx,hy,hu,hv,hj',?_⟩
    simp [tripleExtend,hr.2,hk']

end Window.Pairs
