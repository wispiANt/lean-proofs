module

public import Weighted.Counting

@[expose] public section
open Finset
namespace Weighted
variable {n k r s : ℕ} {C : ℝ} {F G : Family n} {U V J X : PointSet n}

lemma hit_bound {c d : ℕ} (sub : G ⊆ F) (hit : ∀ X ∈ G, ¬ Disjoint J X)
    (cap : ∀ i ∈ J, c * deg F i ≤ d) : c * #G ≤ #J * d := by
  let f := fun i => F.filter fun X => i ∈ X
  have a : G ⊆ J.biUnion f := by
    intro X x
    obtain ⟨i,u,v⟩ := not_disjoint_iff.mp (hit X x)
    exact mem_biUnion.mpr ⟨i,u,mem_filter.mpr ⟨sub x,v⟩⟩
  exact (Nat.mul_le_mul_left _ (card_le_card a)).trans (sum_bound cap)

def Good (V J X : PointSet n) :=
  #(J ∩ X) ≤ 3 ∧ ∀ i, 8 ≤ #(initial V i) → 2 * #(initial V i ∩ X) ≤ #(initial V i)

lemma Large.survivors (p : Scale n k C) (h : Large k r U F) (V : PointSet n)
    (j : #J ≤ 207) : ∃ G ⊆ F, #F < 2 * #G ∧ ∀ X ∈ G, Good V J X := by
  classical
  let E := rich F J 4 ∪ crowded F V 5
  have a := h.fours p j
  have b := h.crowd_bound p V 5
  have c : 10^16 * extCount n k 5 ≤ B n k := p.decay 4
  have := h.big
  have := p.posB
  have small : 2 * #E < #F := by
    have := card_union_le (rich F J 4) (crowded F V 5)
    unfold E
    omega
  refine ⟨F \ E,sdiff_subset,by have := card_le_card_sdiff_add_card (s := F) (t := E); omega,?_⟩
  intro X hx
  obtain ⟨x,e⟩ := mem_sdiff.mp hx
  constructor
  · by_contra! l
    exact e (mem_union_left _ (mem_filter.mpr ⟨x,l⟩))
  intro i hi
  by_contra! z
  apply e
  apply mem_union_right
  apply mem_filter.mpr
  refine ⟨x,#(initial V i ∩ X),by omega,card_le_card (inter_subset_inter ?_ Subset.rfl)⟩
  exact prefix_first z.le

lemma Good.compatible {Y : PointSet n} (x : Good V J X) (y : Good V J Y)
    (u : X ⊆ U) (v : U ⊆ V ∪ J) (j : first V 7 ⊆ J)
    (d : Disjoint (J ∩ X) Y) : Fits V X Y := by
  intro i hi
  obtain ⟨ix,iy⟩ := mem_inter.mp hi
  have ij : i ∉ J := fun m => disjoint_left.mp d (mem_inter.mpr ⟨m,ix⟩) iy
  have iv := (mem_union.mp (v (u ix))).resolve_right ij
  have l : 8 ≤ #(initial V i) := by
    by_contra! e
    exact ij (j (mem_filter.mpr ⟨iv,by omega⟩))
  exact ⟨iv,by have := x.2 i l; have := y.2 i l; omega⟩

lemma Large.transport (h : Large k r U F) (s : OnLayer U r G) (e : #G = #F) :
    Large k r U G := ⟨s,h.rank,h.room,e.symm ▸ h.big,fun a => e.symm ▸ h.main a⟩

theorem observation (p : Scale n k C) (a : Large k r U F) (b : Large k s U G)
    (h : Cross F G) (ca : Cap F) (cb : Cap G) : False := by
  obtain ⟨P,Q,u,v,e,f,c,_,cap,fix⟩ := simultaneous a.sized b.sized h ca cb
  have l := a.transport u e
  have r' := b.transport v f
  let R := high P ∪ high Q
  let V := U \ R
  let J := R ∪ first V 7
  have j : #J ≤ 207 := by
    have := l.high_bound p
    have := r'.high_bound p
    have := card_union_le (high P) (high Q)
    have := first_le V 7
    have := card_union_le R (first V 7)
    unfold J R at *
    omega
  have light : ∀ i ∈ V, i ∈ U ∧ Light P i ∧ Light Q i := by
    intro i hi
    obtain ⟨m,t⟩ := mem_sdiff.mp hi
    simp only [R,high,mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at t
    exact ⟨m,t⟩
  have cl : Closed Q V := by
    intro i hi j hj ij
    obtain ⟨x,y,z⟩ := light i hi
    obtain ⟨x',y',z'⟩ := light j hj
    exact (fix _ x _ x' ij y y' z z').2
  obtain ⟨A,sa,ha,ga⟩ := l.survivors p V j
  obtain ⟨D,sd,hd,gd⟩ := r'.survivors p V j
  obtain ⟨X,x⟩ := card_pos.mp (by omega : 0 < #A)
  have hit : ∀ Y ∈ D, ¬Disjoint (J ∩ X) Y := by
    intro Y y d
    apply collision c cl (sa x) (sd y)
    apply (ga _ x).compatible (gd _ y) (u _ (sa x)).1 _ subset_union_right d
    intro i m
    by_cases t : i ∈ R
    · exact mem_union_right _ (mem_union_left _ t)
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,t⟩)
  have m := hit_bound sd hit (fun i _ => cap i)
  have t := Nat.mul_le_mul_right (#Q) (ga _ x).1
  omega
end Weighted
