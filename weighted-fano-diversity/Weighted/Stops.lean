module

public import Weighted.Observation

@[expose] public section
open Finset
namespace Weighted
variable {n k : ℕ} {C : ℝ} {F G P Q : Family n} {S T : PointSet n}

def cutoff (b t : ℕ) := if t = 1 then 100000*b else if t = 2 then 1000*b
  else if t = 3 then 10*b else b

structure Witness (k : ℕ) (F : Family n) (S : PointSet n) (P : Family n) : Prop where
  pos : 1 ≤ #S
  small : #S ≤ 3
  sub : P ⊆ F
  through : ∀ X ∈ P, S ⊆ X
  big : cutoff (B n k) #S ≤ #P
  cap : ∀ i ∉ S, deg P i ≤ cutoff (B n k) (#S+1)

lemma extend_witness (size : ∀ X ∈ F, #X = k) (s : P ⊆ F)
    (l : 1 ≤ #S) (u : #S ≤ 3) (t : ∀ X ∈ P, S ⊆ X)
    (b : cutoff (B n k) #S ≤ #P) : ∃ T Q, Witness k F T Q ∧ Q ⊆ P := by
  induction hw : 3-#S using Nat.strong_induction_on generalizing S P with
  | _ w ih =>
    subst w
    by_cases cap : ∀ i ∉ S, deg P i ≤ cutoff (B n k) (#S+1)
    · exact ⟨S,P,⟨l,u,s,t,b,cap⟩,Subset.rfl⟩
    push Not at cap
    obtain ⟨i,m,h⟩ := cap
    let R := P.filter (fun X => i ∈ X)
    have r : R ⊆ P := filter_subset _ _
    have e := card_insert_of_notMem m
    have a : ∀ X ∈ R, insert i S ⊆ X := fun X x =>
      insert_subset (mem_filter.mp x).2 (t X (r x))
    have v : #S < 3 := by
      by_contra! z
      have q := extension_bound (fun X x => size _ (s (r x))) a
      rw [e,show #S=3 by omega] at q
      rw [show #S=3 by omega] at h
      exact h.not_ge q
    have j : cutoff (B n k) #(insert i S) ≤ #R := by rw [e]; exact h.le
    obtain ⟨T,Q,g,y⟩ := ih _ (by omega : 3-#(insert i S) < 3-#S)
      (r.trans s) (by omega) (by omega) a j rfl
    exact ⟨T,Q,g,y.trans r⟩

lemma find_witness (p : Scale n k C) (size : ∀ X ∈ F, #X = k) (cross : Cross F F)
    (s : G ⊆ F) (l : 10^12*B n k ≤ #G) : ∃ T Q, Witness k F T Q ∧ Q ⊆ G := by
  have g : Large k k univ G := by
    refine ⟨fun X x => ⟨subset_univ _,size _ (s x)⟩,le_rfl,by simp,by omega,fun _ => l⟩
  have c : Cross G G := fun _ x _ y => cross _ (s x) _ (s y)
  have cap : ¬ Cap G := fun ca => observation p g g c ca ca
  unfold Cap at cap
  push Not at cap
  obtain ⟨i,hi⟩ := cap
  let P := G.filter fun X => i ∈ X
  have v : P ⊆ G := filter_subset _ _
  have a : ∀ X ∈ P, ({i} : PointSet n) ⊆ X :=
    fun X x => singleton_subset_iff.mpr (mem_filter.mp x).2
  have b : cutoff (B n k) #({i} : PointSet n) ≤ #P := by
    simp only [card_singleton,cutoff,ite_true]
    change 100000 * B n k ≤ deg G i
    omega
  obtain ⟨T,Q,y,u⟩ := extend_witness size (v.trans s) (by simp) (by simp) a b
  exact ⟨T,Q,y,u.trans v⟩

lemma Witness.heavy (w : Witness k F S P) (s : #S = 3) :
    10 * B n k ≤ #(F.filter fun X => S ⊆ X) := by
  have b := w.big
  rw [s] at b
  exact b.trans (card_le_card fun X x => mem_filter.mpr ⟨w.sub x,w.through _ x⟩)

lemma Witness.clean (w : Witness k F S P) (d : Disjoint S T) (t : #T ≤ 3) :
    ∃ G ⊆ P, (∀ X ∈ G, X ∩ (S ∪ T) = S) ∧ 7*B n k ≤ #G ∧
      (#S < 3 → 500*B n k ≤ #G ∧ ∀ i ∉ S, 10*deg G i ≤ #G) := by
  classical
  let E := P.filter fun X => ¬Disjoint T X
  let G := P \ E
  have sub : G ⊆ P := sdiff_subset
  have b := hit_bound (G := E) (F := P) (J := T) (c := 1) (d := cutoff (B n k) (#S+1))
    (filter_subset _ _) (fun X x => (mem_filter.mp x).2)
    (fun i hi => by rw [one_mul]; exact w.cap i (disjoint_left.mp d.symm hi))
  have y := b.trans (Nat.mul_le_mul_right _ t)
  have m : #G + #E = #P := card_sdiff_add_card_eq_card (filter_subset _ _)
  have a := w.big
  have l := w.pos
  have u := w.small
  refine ⟨G,sub,?_,?_,?_⟩
  · intro X x
    have e : Disjoint T X := by
      by_contra ne
      exact (mem_sdiff.mp x).2 (mem_filter.mpr ⟨sub x,ne⟩)
    rw [inter_union_distrib_left,inter_eq_right.mpr (w.through _ (sub x)),
      disjoint_iff_inter_eq_empty.mp e.symm,union_empty]
  · interval_cases #S <;> norm_num [cutoff] at a y <;> omega
  intro sm
  constructor
  · interval_cases #S <;> norm_num [cutoff] at a y <;> omega
  intro i hi
  have v : deg G i ≤ cutoff (B n k) (#S+1) :=
    (card_le_card (filter_subset_filter _ sub)).trans (w.cap i hi)
  interval_cases #S <;> norm_num [cutoff] at a y v <;> omega

lemma Witness.avoid_contra (p : Scale n k C) (size : ∀ X ∈ F, #X = k)
    (meet : Cross F F) (w : Witness k F S P) (v : Witness k F T Q)
    (d : Disjoint S T) (t : #T = 3) : False := by
  obtain ⟨G,s,g,l,_⟩ := w.clean d v.small
  have a : G ⊆ sectionAt F T ∅ := by
    intro X x
    apply mem_filter.mpr
    refine ⟨w.sub (s x),disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr ?_)⟩
    intro i ix it
    have m : i ∈ X ∩ (S ∪ T) := mem_inter.mpr ⟨ix,mem_union_right _ it⟩
    rw [g X x] at m
    exact disjoint_left.mp d m it
  have := heavy_avoid p size meet t (v.heavy t)
  have := l.trans (card_le_card a)
  have := p.posB
  omega
end Weighted
