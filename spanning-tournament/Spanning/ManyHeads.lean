module

public import Spanning.Triangle

@[expose] public section
namespace Spanning
open Classical

/-- If at least k vertices survive on the opposite side, then at least
k distinct tails can send an arc back across the cut. Otherwise deleting
these tails together with the separator violates vertex connectivity. -/
theorem large_heads {n k : Nat} {D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}
    (h : Strong D (2*k-1)) (hs : s.length < k) (left : ∃ x, x ∉ s ∧ X x)
    (right : ∀ L : List (Fin n), L.length < k → ∃ v, v ∉ s ∧ ¬ X v ∧ v ∉ L) :
    ∃ L : List (Fin n), L.Nodup ∧ k ≤ L.length ∧
      ∀ y, y ∈ L ↔ y ∉ s ∧ ¬ X y ∧ ∃ x, x ∉ s ∧ X x ∧ D y x := by
  let L := (List.finRange n).filter fun y =>
    decide (y ∉ s ∧ ¬ X y ∧ ∃ x, x ∉ s ∧ X x ∧ D y x)
  have mem (y) : y ∈ L ↔ y ∉ s ∧ ¬ X y ∧ ∃ x, x ∉ s ∧ X x ∧ D y x := by
    simp [L,List.mem_finRange]
  refine ⟨L,(List.nodup_finRange n).filter _,?_,mem⟩
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨x,hx,xx⟩ := left
  obtain ⟨v,hv,nv,vl⟩ := right L lt
  let R := (List.finRange n).filter fun i => decide (i ∈ s ++ L)
  have nd : R.Nodup := (List.nodup_finRange n).filter _
  have deleted (i) : i ∈ R ↔ i ∈ s ∨ i ∈ L := by simp [R,List.mem_finRange]
  have sub : R ⊆ s ++ L := fun i e => List.mem_append.mpr ((deleted i).mp e)
  have small := nd.length_le_of_subset sub
  rw [List.length_append] at small
  have xs : x ∉ R := by rw [deleted,mem]; simp [hx,xx]
  have vs : v ∉ R := by rw [deleted]; simp [hv,vl]
  obtain ⟨a,b,ha,hb,na,xb,e⟩ :=
    (strong_iff_cuts.mp h).2 R nd (by omega) (fun i => ¬ X i) v x vs xs nv (fun f => f xx)
  rw [deleted,not_or] at ha hb
  exact ha.2 ((mem a).mpr ⟨ha.1,na,b,hb.1,Classical.byContradiction xb,e⟩)

/-- A source side with at least four opposite survivors admits at least
four distinct tails of available arcs back into the source side. -/
theorem many_heads {n : Nat} {T D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}
    (h : Strong D 7) (_m : Minimum T D) (hs : s.length < 4) (_cut : Sep T s X)
    (left : ∃ x, x ∉ s ∧ X x)
    (right : ∀ L : List (Fin n), L.length ≤ 3 → ∃ v, v ∉ s ∧ ¬ X v ∧ v ∉ L) :
    ∃ L : List (Fin n), L.Nodup ∧ 4 ≤ L.length ∧
      ∀ y ∈ L, y ∉ s ∧ ¬ X y ∧ ∃ x, x ∉ s ∧ X x ∧ D y x := by
  obtain ⟨L,nd,len,mem⟩ := large_heads (k := 4) h hs left (fun l hl => right l (by omega))
  exact ⟨L,nd,len,fun y => (mem y).mp⟩

end Spanning
