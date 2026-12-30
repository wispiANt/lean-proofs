module

public import Spanning.Separation
public import Spanning.Matching

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {D T : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}

def Back (D : Digraph n) (s : List (Fin n)) (X : Fin n → Prop) : Digraph n :=
  fun x y => x ∉ s ∧ X x ∧ y ∉ s ∧ ¬ X y ∧ D y x

/-- Every surviving vertex on the source side has a surviving predecessor there. -/
private theorem previous (t : Tournament T) (deg : ∀ v, 3 ≤ indeg T v)
    (hs : s.length < 3) (cut : Sep T s X) {x : Fin n} (hx : x ∉ s) (ax : X x) :
    ∃ y, y ∉ s ∧ X y ∧ T y x := by
  apply Classical.byContradiction
  intro bad
  let P := (List.finRange n).filter (fun a => decide (T a x))
  have nd : P.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have sub : P ⊆ s := by
    intro a ha
    have e : T a x := of_decide_eq_true (List.mem_filter.mp ha).2
    apply Classical.byContradiction
    intro h
    have na : ¬ X a := fun aa => bad ⟨a,h,aa,e⟩
    exact t.2 a x e (cut x a hx h ax na)
  have low := deg x
  rw [indeg_eq_filter] at low
  exact Nat.not_le_of_lt hs (Nat.le_trans low (nd.length_le_of_subset sub))

/-- Two predecessor steps yield three distinct vertices in a tournament. -/
private theorem side_survives (t : Tournament T) (deg : ∀ v, 3 ≤ indeg T v)
    (hs : s.length < 3) (cut : Sep T s X) (left : ∃ x, x ∉ s ∧ X x)
    (L : List (Fin n)) (short : L.length ≤ 2) :
    ∃ x, x ∉ s ∧ X x ∧ x ∉ L := by
  obtain ⟨a,ha,xa⟩ := left
  obtain ⟨b,hb,xb,ba⟩ := previous t deg hs cut ha xa
  obtain ⟨c,hc,xc,cb⟩ := previous t deg hs cut hb xb
  have ab : a ≠ b := fun e => t.1.1 b (e ▸ ba)
  have bc : b ≠ c := fun e => t.1.1 c (e ▸ cb)
  have ac : a ≠ c := fun e => t.2 b a ba (e.symm ▸ cb)
  have nd : [a,b,c].Nodup := by simp [ab,bc,ac]
  apply Classical.byContradiction
  intro bad
  have mem (v) (hv : v ∉ s) (xv : X v) : v ∈ L :=
    Classical.byContradiction fun h => bad ⟨v,hv,xv,h⟩
  have sub : [a,b,c] ⊆ L := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact mem _ ha xa
    · exact mem _ hb xb
    · exact mem _ hc xc
  have bound := nd.length_le_of_subset sub
  simp at bound
  omega

/-- Avoid at most two prescribed endpoints by deleting them on their respective
sides along with the separator, then cross the remaining cut in D. -/
theorem cross_matching (h : Strong D 5) (t : Tournament T)
    (deg : ∀ v, 3 ≤ indeg T v ∧ 3 ≤ indeg (rev T) v)
    (hs : s.length < 3) (cut : Sep T s X)
    (left : ∃ x, x ∉ s ∧ X x) (right : ∃ y, y ∉ s ∧ ¬ X y) :
    ∃ a b c u v w, [a,b,c].Nodup ∧ [u,v,w].Nodup ∧
      Back D s X a u ∧ Back D s X b v ∧ Back D s X c w := by
  apply matching_three
  intro L R short
  have dual : Sep (rev T) s (fun v => ¬ X v) := by
    intro a b ha hb na nb
    exact cut b a hb ha (Classical.byContradiction nb) na
  obtain ⟨x,hx,ax,lx⟩ := side_survives t (fun v => (deg v).1) hs cut left L (by omega)
  obtain ⟨y,hy,ay,ry⟩ := side_survives (rev_tournament t) (fun v => (deg v).2)
    hs dual right R (by omega)
  let del := (List.finRange n).filter fun v =>
    decide (v ∈ s ∨ (X v ∧ v ∈ L) ∨ (¬ X v ∧ v ∈ R))
  have mem (v) : v ∈ del ↔ v ∈ s ∨ (X v ∧ v ∈ L) ∨ (¬ X v ∧ v ∈ R) := by
    simp [del,List.mem_finRange]
  have nd : del.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have sub : del ⊆ s ++ L ++ R := by
    intro a ha
    rw [mem] at ha
    simp only [List.mem_append]
    grind
  have small := nd.length_le_of_subset sub
  simp only [List.length_append] at small
  have sx : x ∉ del := by simp [mem,hx,ax,lx]
  have sy : y ∉ del := by simp [mem,hy,ay,ry]
  obtain ⟨a,b,ha,hb,na,nn,e⟩ :=
    (strong_iff_cuts.mp h).2 del nd (by omega) (fun v => ¬ X v) y x sy sx ay (fun f => f ax)
  have xb : X b := Classical.byContradiction nn
  simp only [mem,not_or] at ha hb
  exact ⟨b,a,fun f => hb.2.1 ⟨xb,f⟩,fun f => ha.2.2 ⟨na,f⟩,hb.1,xb,ha.1,na,e⟩

end Spanning
