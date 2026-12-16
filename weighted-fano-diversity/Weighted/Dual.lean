module

public import Weighted.RankThree

@[expose] public section
open Finset
namespace Weighted
variable {n : ℕ} {H : Family n} {S T : PointSet n}

def Contains (H : Family n) (S : PointSet n) := ∃ T ∈ H, T ⊆ S

theorem Plane.dual (p : Plane H) (sub : S ⊆ supp H) :
    Contains H S ↔ ∀ T ∈ H, ¬Disjoint S T := by
  constructor
  · rintro ⟨U,u,s⟩ T t d
    exact p.meet _ u _ t (d.mono_left s)
  intro hit
  by_contra h
  have e : ∀ T ∈ H, #(S ∩ T) = 1 ∨ #(S ∩ T) = 2 := by
    intro T ht
    have l := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hit T ht))
    have u : #(S ∩ T) < #T := by
      apply card_lt_card
      refine ⟨inter_subset_right,fun g => h ⟨_,ht,g.trans inter_subset_left⟩⟩
    rw [p.size _ ht] at u
    omega
  have inc : ∑ T ∈ H, #(S ∩ T) = #S * 3 :=
    sum_card_inter (fun i hi => p.regular i (sub hi))
  let g := fun T => (S ∩ T).powersetCard 2
  have eq : S.powersetCard 2 = H.biUnion g := by
    ext U
    rw [mem_biUnion]
    constructor
    · intro u
      obtain ⟨us,sz⟩ := mem_powersetCard.mp u
      obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp sz
      obtain ⟨T,⟨t,it,jt⟩,_⟩ := p.pairs i (sub (us (by simp))) j (sub (us (by simp))) ij
      refine ⟨T,t,mem_powersetCard.mpr ⟨subset_inter us ?_,by simp [ij]⟩⟩
      simp [insert_subset_iff,it,jt]
    rintro ⟨T,t,m⟩
    obtain ⟨u,v⟩ := mem_powersetCard.mp m
    exact mem_powersetCard.mpr ⟨u.trans inter_subset_left,v⟩
  have dis : (H : Set (PointSet n)).PairwiseDisjoint g := by
    intro T t U u ne
    apply disjoint_left.mpr
    intro V vt vu
    obtain ⟨v,sz⟩ := mem_powersetCard.mp vt
    have w := (mem_powersetCard.mp vu).1
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp sz
    have it := mem_inter.mp (v (show i ∈ ({i,j} : PointSet n) by simp))
    have jt := mem_inter.mp (v (show j ∈ ({i,j} : PointSet n) by simp))
    apply ne
    exact (p.pairs i (sub it.1) j (sub jt.1) ij).unique ⟨t,it.2,jt.2⟩
      ⟨u,(mem_inter.mp (w (by simp))).2,(mem_inter.mp (w (by simp))).2⟩
  have count : (#S).choose 2 + 7 = #S * 3 := by
    rw [← card_powersetCard,eq,card_biUnion dis,← p.lines,card_eq_sum_ones H,
      ← sum_add_distrib,← inc]
    apply sum_congr rfl
    intro T ht
    unfold g
    rw [card_powersetCard]
    rcases e T ht with r|r <;> rw [r] <;> decide
  have b := (card_le_card sub).trans p.seven.le
  interval_cases m : #S <;> contradiction

lemma Plane.quartet (p : Plane H) :
    S ∈ quartets H ↔ S ⊆ supp H ∧ #S = 4 ∧ Contains H S := by
  unfold quartets
  rw [mem_sdiff,mem_powersetCard]
  constructor
  · rintro ⟨⟨s,sz⟩,u⟩
    refine ⟨s,sz,(p.dual s).mpr ?_⟩
    intro T ht d
    apply u
    refine mem_image.mpr ⟨T,ht,Eq.symm (eq_of_subset_of_card_le
      (subset_sdiff.mpr ⟨s,d⟩) ?_)⟩
    rw [card_sdiff_of_subset (in_supp ht),p.seven,p.size _ ht,sz]
  rintro ⟨s,sz,h⟩
  refine ⟨⟨s,sz⟩,?_⟩
  rintro hs
  obtain ⟨T,t,rfl⟩ := mem_image.mp hs
  exact (p.dual s).mp h T t (disjoint_left.mpr fun _ i => (mem_sdiff.mp i).2)

lemma Plane.quartet_counts (p : Plane H) :
    #(quartets H) = 28 ∧ ∀ i ∈ supp H, deg (quartets H) i = 16 := by
  let S := supp H
  let G := H.image fun T => S \ T
  have inj : Set.InjOn (fun T => S \ T) (H : Set (PointSet n)) := by
    intro T ht U hu e
    simpa only [S,Finset.sdiff_sdiff_eq_self (in_supp ht),Finset.sdiff_sdiff_eq_self (in_supp hu)]
      using congrArg (fun X => supp H \ X) e
  have sub : G ⊆ S.powersetCard 4 := by
    intro V hv
    obtain ⟨T,t,rfl⟩ := mem_image.mp hv
    exact mem_powersetCard.mpr ⟨sdiff_subset,by
      rw [card_sdiff_of_subset (in_supp t),p.seven,p.size T t]⟩
  constructor
  · change #(S.powersetCard 4 \ G) = 28
    rw [card_sdiff_of_subset sub,card_image_of_injOn inj,card_powersetCard,p.lines,p.seven]
    decide
  intro i hi
  have a : deg G i = 4 := by
    unfold deg G
    rw [filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]
    simp only [mem_sdiff,show i ∈ S from hi,true_and]
    have b : deg H i + #(side H i) = #H := card_filter_add_card_filter_not (fun T => i ∈ T)
    rw [p.regular i hi,p.lines] at b
    change #(side H i) = 4
    omega
  have b : deg (S.powersetCard 4) i = 20 := by
    have eq : ((S.powersetCard 4).filter (fun X => i ∈ X)) =
        ((S.erase i).powersetCard 3).image (insert i) := by
      ext X
      rw [mem_filter,mem_powersetCard,mem_image]
      constructor
      · rintro ⟨⟨s,c⟩,m⟩
        exact ⟨_,mem_powersetCard.mpr ⟨erase_subset_erase _ s,by rw [card_erase_of_mem m,c]⟩,
          insert_erase m⟩
      rintro ⟨T,t,rfl⟩
      obtain ⟨s,c⟩ := mem_powersetCard.mp t
      have m : i ∉ T := fun h => (mem_erase.mp (s h)).1 rfl
      exact ⟨⟨insert_subset hi (s.trans (erase_subset _ _)),by rw [card_insert_of_notMem m,c]⟩,
        mem_insert_self ..⟩
    unfold deg
    rw [eq,card_image_of_injOn,card_powersetCard,card_erase_of_mem hi,p.seven]
    · decide
    intro T ht U hu e
    have absent : ∀ T ∈ (S.erase i).powersetCard 3, i ∉ T :=
      fun T h m => (mem_erase.mp ((mem_powersetCard.mp h).1 m)).1 rfl
    simpa only [erase_insert (absent T ht),erase_insert (absent U hu)]
      using congrArg (fun X => erase X i) e
  change deg (S.powersetCard 4 \ G) i = 16
  unfold deg at *
  have ef : (S.powersetCard 4 \ G).filter (fun X => i ∈ X) =
      (S.powersetCard 4).filter (fun X => i ∈ X) \ G.filter (fun X => i ∈ X) := by
    ext; simp; tauto
  rw [ef,card_sdiff_of_subset (filter_subset_filter _ sub),a,b]

end Weighted
