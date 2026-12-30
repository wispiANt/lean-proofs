module

public import Spanning.SelectEdge

@[expose] public section
namespace Spanning.Order22
open Classical
variable {n : Nat} {T D : Digraph n} {X Y : List (Fin n)}

def Balanced (T : Digraph n) : Prop := ∀ x, 10 ≤ indeg T x ∧ 10 ≤ indeg (rev T) x

theorem Balanced.dual (bal : Balanced T) : Balanced (rev T) :=
  fun x => (bal x).symm

/-- Every five-vertex source is regular internally and all exterior
vertices treat its members alike. -/
theorem uniform (order : n = 22) (t : Tournament T) (bal : Balanced T)
    (b : Bad 9 T X Y) (lx : X.length = 5) :
    (∀ x ∈ X, indeg T x = 10 ∧ entries (rev T) X x = 2) ∧
    ∀ z, z ∉ X → (∀ x ∈ X, T x z) ∨ (∀ x ∈ X, T z x) := by
  have ly := b.size
  let P (x) := X.filter fun i => decide (rev T i x)
  have nd (x) : (P x ++ Y).Nodup := by
    refine List.nodup_append.mpr ⟨b.nx.filter _,b.ny,?_⟩
    intro i hi j hj e
    exact b.disjoint t i (List.mem_filter.mp hi).1 (e.symm ▸ hj)
  let O (x) := (List.finRange n).filter fun i => decide (rev T i x)
  have sub (x) (hx : x ∈ X) : P x ++ Y ⊆ O x := by
    intro i hi
    refine List.mem_filter.mpr ⟨List.mem_finRange i,?_⟩
    rcases List.mem_append.mp hi with p|q
    · exact (List.mem_filter.mp p).2
    · exact decide_eq_true (b.cross x hx i q)
  have cap (x) (hx : x ∈ X) :
      entries (rev T) X x + Y.length ≤ indeg (rev T) x ∧ indeg (rev T) x ≤ 11 := by
    have := (nd x).length_le_of_subset (sub x hx)
    rw [List.length_append] at this
    have le := (bal x).1
    have eq := indeg_add_rev t x
    exact ⟨by rw [indeg_eq_filter]; exact this,by omega⟩
  have reg := (score_limit (g := 2) (rev_tournament t) b.nx
    (fun x hx => by have := cap x hx; omega)).2 lx
  constructor
  · intro x hx
    obtain ⟨le,ub⟩ := cap x hx
    have := reg x hx
    have := indeg_add_rev t x
    exact ⟨by omega,reg x hx⟩
  intro z zx
  by_cases zy : z ∈ Y
  · exact .inl (fun x hx => b.cross x hx z zy)
  right
  intro x hx
  have ne : z ≠ x := fun e => zx (e.symm ▸ hx)
  apply (t.1.2 z x ne).resolve_right
  intro e
  have fresh : z ∉ P x ++ Y := fun h =>
    (List.mem_append.mp h).elim (fun p => zx (List.mem_filter.mp p).1) zy
  have nd' := List.nodup_cons.mpr ⟨fresh,nd x⟩
  have sub' : z :: (P x ++ Y) ⊆ O x := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|p
    · exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true e⟩
    · exact sub x hx p
  have size := nd'.length_le_of_subset sub'
  rw [List.length_cons,List.length_append] at size
  have ub := (cap x hx).2
  rw [indeg_eq_filter] at ub
  have eq : (P x).length = 2 := reg x hx
  change (O x).length ≤ 11 at ub
  omega

/-- Fourteen or more vertices cannot all have the lower degree. -/
theorem high_arc (order : n = 22) (t : Tournament T) (bal : Balanced T)
    (d : Semicomplete D) (h : Strong D 17) (b : Bad 9 T X Y) (lx : X.length = 5) :
    ∃ x ∈ X, ∃ y ∈ Y, D y x ∧ indeg T y = 11 := by
  have low := (uniform order t bal b lx).1
  have up (v) : indeg T v ≤ 11 := by
    have := indeg_add_rev t v
    have := (bal v).2
    omega
  obtain ⟨y,hy,deg⟩ : ∃ y ∈ Y, indeg T y = 11 := by
    apply Classical.byContradiction
    intro no
    let p (i) := decide (i ∈ X ++ Y)
    have cost (L : List (Fin n)) :
        (L.map (indeg T)).sum + (L.filter p).length ≤ 11*L.length := by
      induction L with
      | nil => simp
      | cons i l ih =>
        have le := up i
        by_cases e : p i = true
        · have small : indeg T i ≤ 10 := by
            rcases List.mem_append.mp (of_decide_eq_true e) with x|y
            · exact Nat.le_of_eq (low i x).1
            · have notEleven : indeg T i ≠ 11 := fun eq => no ⟨i,y,eq⟩
              omega
          simp [e]
          omega
        · simp [e]
          omega
    have inc : X ++ Y ⊆ (List.finRange n).filter p :=
      fun i hi => List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true hi⟩
    have many := (b.nd t).length_le_of_subset inc
    rw [List.length_append] at many
    have bound := cost (List.finRange n)
    have cnt := internal_count t (List.nodup_finRange n)
    have eq : entries T (List.finRange n) = indeg T :=
      funext fun v => (indeg_eq_filter T v).symm
    rw [eq,List.length_finRange] at cnt
    rw [List.length_finRange] at bound
    have := b.size
    have sq : n*n = 484 := by rw [order]
    omega
  suffices exists_arc : ∃ x ∈ X, D y x by
    obtain ⟨x,hx,e⟩ := exists_arc
    exact ⟨x,hx,y,hy,e,deg⟩
  apply Classical.byContradiction
  intro no
  let P := (List.finRange n).filter fun i => decide (D y i)
  have big : 17 ≤ P.length := by
    have := strong_indeg (rev_strong h) d.1 y
    rw [indeg_eq_filter] at this
    exact this
  have nd : (y :: (X ++ P)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨b.nx,(List.nodup_finRange n).filter _,?_⟩⟩
    · have := b.dual.disjoint (rev_tournament t) y hy
      simp [P,this,d.1]
    intro i hi j hj e
    subst j
    exact no ⟨i,hi,of_decide_eq_true (List.mem_filter.mp hj).2⟩
  have := nd.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
  rw [List.length_cons,List.length_append,List.length_finRange] at this
  omega

end Spanning.Order22
