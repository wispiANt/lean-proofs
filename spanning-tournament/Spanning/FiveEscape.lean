module

public import Spanning.Separation

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T D : Digraph n} {s F : List (Fin n)} {X : Fin n → Prop}

/-- Remove repetitions in a short deletion list before invoking vertex strength. -/
private theorem cross_short (h : Strong D 9) (r : List (Fin n)) (short : r.length < 9) :
    Crosses D r := by
  let R := (List.finRange n).filter fun a => decide (a ∈ r)
  have mem (a) : a ∈ R ↔ a ∈ r := by simp [R,List.mem_finRange]
  have nd : R.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have sub : R ⊆ r := fun a => (mem a).mp
  have len := Nat.lt_of_le_of_lt (nd.length_le_of_subset sub) short
  simpa only [Crosses,mem] using (strong_iff_cuts.mp h).2 R nd len

/-- If at most three source vertices receive a backward arc, then they
exhaust the source side, as deleting them and s still leaves D strong. -/
private theorem source_bound (h : Strong D 9) (hs : s.length < 5)
    (len : F.length = 5)
    (mem : ∀ y, y ∈ F ↔ y ∉ s ∧ ¬ X y ∧ ∃ x, x ∉ s ∧ X x ∧ D y x)
    (small : ∀ A : List (Fin n), A.Nodup →
      (∀ x ∈ A, x ∉ s ∧ X x ∧ ∃ y ∈ F, D y x) → A.length ≤ 3) :
    ∃ A : List (Fin n), A.Nodup ∧ A.length ≤ 3 ∧ ∀ x, x ∈ A ↔ x ∉ s ∧ X x := by
  let A := (List.finRange n).filter fun x => decide (x ∉ s ∧ X x ∧ ∃ y ∈ F, D y x)
  have ma (x) : x ∈ A ↔ x ∉ s ∧ X x ∧ ∃ y ∈ F, D y x := by simp [A,List.mem_finRange]
  have nd : A.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have la := small A nd (fun x => (ma x).mp)
  refine ⟨A,nd,la,fun x => ⟨fun e => ⟨((ma x).mp e).1,((ma x).mp e).2.1⟩,?_⟩⟩
  rintro ⟨hx,xx⟩
  apply Classical.byContradiction
  intro miss
  have someF : ∃ y, y ∈ F := by
    cases F with
    | nil => simp at len
    | cons y l => exact ⟨y,by simp⟩
  obtain ⟨y,fy⟩ := someF
  obtain ⟨hy,ny,_⟩ := (mem y).mp fy
  have ay : y ∉ A := fun e => ny ((ma y).mp e).2.1
  obtain ⟨v,u,hv,hu,nv,nu,e⟩ := cross_short h (s ++ A) (by rw [List.length_append]; omega)
    (fun p => ¬ X p) y x (by simp [hy,ay]) (by simp [hx,miss]) ny (fun f => f xx)
  simp only [List.mem_append,not_or] at hv hu
  have xu : X u := Classical.byContradiction nu
  have fv := (mem v).mpr ⟨hv.1,nv,u,hu.1,xu,e⟩
  exact hu.2 ((ma u).mpr ⟨hu.1,xu,v,fv,e⟩)

/-- The five heads cannot all dominate the exterior of their side.
An entry from that exterior would extend a flexible path to a vertex
whose indegree is too high for the minimum potential. -/
theorem five_escape (hn : 14 ≤ n) (h : Strong D 9) (m : Minimum T D)
    (hs : s.length < 5) (cut : Sep T s X) (left : ∃ x, x ∉ s ∧ X x)
    (nf : F.Nodup) (len : F.length = 5)
    (mem : ∀ y, y ∈ F ↔ y ∉ s ∧ ¬ X y ∧ ∃ x, x ∉ s ∧ X x ∧ D y x)
    (beats : ∀ y ∈ F, ∀ v, v ∉ s → ¬ X v → v ∉ F → T y v)
    (small : ∀ A : List (Fin n), A.Nodup →
      (∀ x ∈ A, x ∉ s ∧ X x ∧ ∃ y ∈ F, D y x) → A.length ≤ 3) : False := by
  obtain ⟨A,nd,la,ma⟩ := source_bound h hs len mem small
  have exterior : ∃ i, i ∉ s ++ A ++ F := by
    apply Classical.byContradiction
    intro no
    have sub : List.finRange n ⊆ s ++ A ++ F :=
      fun i _ => Classical.byContradiction fun f => no ⟨i,f⟩
    have := (List.nodup_finRange n).length_le_of_subset sub
    simp only [List.length_finRange,List.length_append] at this
    omega
  obtain ⟨i,hi⟩ := exterior
  simp only [List.mem_append,not_or] at hi
  obtain ⟨j,hj,xj⟩ := left
  have aj := (ma j).mpr ⟨hj,xj⟩
  obtain ⟨v,y,hv,hy,out,inside,vy⟩ := cross_short h s (by omega)
    (fun p => p ∉ A ++ F) i j hi.1.1 hj (by simp [hi.1.2,hi.2])
    (fun f => f (List.mem_append.mpr (.inl aj)))
  have nv : ¬ X v := fun e => out (List.mem_append.mpr (.inl ((ma v).mpr ⟨hv,e⟩)))
  have vf : v ∉ F := fun f => out (List.mem_append.mpr (.inr f))
  have fy : y ∈ F := by
    rcases List.mem_append.mp (Classical.byContradiction inside) with a|f
    · exact False.elim (vf ((mem v).mpr ⟨hv,nv,y,hy,((ma y).mp a).2,vy⟩))
    · exact f
  obtain ⟨_,ny,x,hx,xx,yx⟩ := (mem y).mp fy
  have xy : Flex T D x y := ⟨cut x y hx hy xx ny,yx⟩
  have yv : Flex T D y v := ⟨beats y fy v hv nv vf,vy⟩
  have bound := reachable_bound m (.step (.step (.refl (by simp)) xy (by simp)) yv (by simp))
  let P (a) := (List.finRange n).filter fun b => decide (T b a)
  have mp (a b) : b ∈ P a ↔ T b a := by simp [P,List.mem_finRange]
  have np : (P x).Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have fresh : x ∉ P x := fun e => m.1.1.1 x ((mp x x).mp e)
  have sub : x :: P x ⊆ A ++ s := by
    intro u hu
    rw [List.mem_append]
    rcases List.mem_cons.mp hu with rfl|p
    · exact .inl ((ma _).mpr ⟨hx,xx⟩)
    by_cases us : u ∈ s
    · exact .inr us
    have xu : X u := Classical.byContradiction fun nu =>
      m.1.2 u x ((mp x u).mp p) (cut x u hx us xx nu)
    exact .inl ((ma u).mpr ⟨us,xu⟩)
  have upper := (List.nodup_cons.mpr ⟨fresh,np⟩).length_le_of_subset sub
  have both : (A ++ F).Nodup := by
    refine List.nodup_append.mpr ⟨nd,nf,?_⟩
    intro a ha b hb e
    subst b
    exact ((mem a).mp hb).2.1 ((ma a).mp ha).2
  have incl : A ++ F ⊆ P v := by
    intro u hu
    apply (mp v u).mpr
    rcases List.mem_append.mp hu with a|f
    · obtain ⟨us,xu⟩ := (ma u).mp a
      exact cut u v us hv xu nv
    · exact beats u f v hv nv vf
  have lower := both.length_le_of_subset incl
  simp only [List.length_cons,List.length_append] at lower upper
  rw [indeg_eq_filter,indeg_eq_filter] at bound
  change (P v).length ≤ (P x).length + 1 at bound
  omega

end Spanning
