module

public import Spanning.SixSideLow
public import Spanning.TenTriangle

@[expose] public section
namespace Spanning.SixSide
open Classical
variable {n k : Nat} {T W : Digraph n} {X Y U V : List (Fin n)} {x y z : Fin n}

structure Cycle (k : Nat) (T W : Digraph n) (X Y : List (Fin n)) (x y z : Fin n) : Prop where
  t : Tournament T
  tw : Tournament W
  b : Bad k T X Y
  f : Floor k X.length T
  hx : x ∈ X
  hy : y ∈ Y
  zx : z ∉ X
  zy : z ∉ Y
  clean : ∀ j, j ∉ X → j ∉ Y → T j x
  beats : ∀ i ∈ X, T z i
  deg : ∀ i, k ≤ indeg T i
  same : ∀ i, indeg W i = indeg T i
  yx : W y x
  xz : W x z
  zY : W z y
  arcs : ∀ i j, W i j → T i j ∨ (i = y ∧ j = x) ∨ (i = x ∧ j = z) ∨ (i = z ∧ j = y)

namespace Cycle
variable (p : Cycle k T W X Y x y z)
include p

theorem off (i j) (ij : T i j) (a : i ≠ x ∨ j ≠ y) (b : i ≠ z ∨ j ≠ x)
    (c : i ≠ y ∨ j ≠ z) : W i j := by
  apply (p.tw.1.2 i j (fun e => p.t.1.1 j (e ▸ ij))).resolve_right
  intro ji
  rcases p.arcs _ _ ji with old|e|e|e
  · exact p.t.2 i j ij old
  · exact a.elim (· e.2) (· e.1)
  · exact b.elim (· e.2) (· e.1)
  · exact c.elim (· e.2) (· e.1)

theorem xy (i) (ix : i ∈ X) (j) (jy : j ∈ Y) (ne : i ≠ x ∨ j ≠ y) : W i j :=
  p.off i j (p.b.cross i ix j jy) ne (.inl (fun e => p.zx (e ▸ ix)))
    (.inr (fun e => p.zy (e ▸ jy)))

theorem miss (c : Bad k W U V) (u) (hu : u ∈ U) (uy : u ∈ Y) (xv : x ∉ V)
    (i) (ix : i ∈ X) : i ∉ V := by
  intro iv
  exact p.tw.2 _ _ (p.xy i ix u uy (.inl (fun e => xv (e ▸ iv)))) (c.cross _ hu _ iv)

theorem shrink (c : Bad k W U V) (large : 3 ≤ U.length) (small : U.length ≤ X.length)
    (i) (hi : i ∈ U) (xv : x ∉ V)
    (old : ∀ a ∈ U, a ≠ i → ∀ q ∈ V, T a q)
    (wins : ∀ a ∈ U, a ≠ i → T a x) : False := by
  have len := List.length_erase_of_mem hi
  have := c.size
  have cut : Bad k T (U.erase i) (x :: V) := by
    refine ⟨c.nx.erase _,List.nodup_cons.mpr ⟨xv,c.ny⟩,by omega,by simp,
      by rw [List.length_cons]; omega,?_⟩
    intro a ha q hq
    obtain ⟨ne,au⟩ := c.nx.mem_erase_iff.mp ha
    rcases List.mem_cons.mp hq with rfl|qv
    · exact wins a au ne
    exact old a au ne q qv
  have := (p.f _ _ cut).1
  omega

/-- If x beats the separator vertex across the new cut, U needs two
separator predecessors of x. Their internal scores cannot fit in X ∪ H. -/
theorem tail (shape : (X.length = 6 ∧ ∀ i ∈ X, k < indeg T i) ∨
    (X.length = 5 ∧ ∃ a, ∀ i ∈ X, i ≠ a → k < indeg T i)) (c : Bad k W U V) (large : 3 ≤ U.length) (small : U.length ≤ X.length)
    (xu : x ∈ U) (zv : z ∈ V) : False := by
  have xv := c.disjoint p.tw x xu
  have zu : z ∉ U := fun e => c.disjoint p.tw z e zv
  have yu : y ∉ U := fun e => p.tw.2 _ _ p.zY (c.cross y e z zv)
  have old (i) (hi : i ∈ U) (ne : i ≠ x) (j) (hj : j ∈ V) : T i j := by
    rcases p.arcs _ _ (c.cross i hi j hj) with a|a|a|a
    · exact a
    · exact False.elim (yu (a.1 ▸ hi))
    · exact False.elim (ne a.1)
    · exact False.elim (zu (a.1 ▸ hi))
  have outside (i) (hi : i ∈ U) (ne : i ≠ x) : i ∉ X :=
    fun e => p.t.2 _ _ (p.beats i e) (old i hi ne z zv)
  by_cases meet : ∃ i ∈ U, i ∈ Y
  case neg =>
    exact p.shrink c large small x xu xv old
      (fun i hi ne => p.clean i (outside i hi ne) (fun e => meet ⟨i,hi,e⟩))
  obtain ⟨u,hu,uy⟩ := meet
  obtain ⟨H,B,nh,nb,len,mh,mb⟩ := split_vertices (U.erase x) (· ∉ Y) (c.nx.erase _)
  rw [List.length_erase_of_mem xu] at len
  have hmem (i) : i ∈ H ↔ (i ≠ x ∧ i ∈ U) ∧ i ∉ Y := by rw [mh,c.nx.mem_erase_iff]
  have bmem (i) : i ∈ B ↔ (i ≠ x ∧ i ∈ U) ∧ i ∈ Y := by rw [mb,c.nx.mem_erase_iff,not_not]
  have nd : (X ++ H).Nodup := List.nodup_append.mpr
    ⟨p.b.nx,nh,fun i hi j hj e => outside j ((hmem j).mp hj).1.2 ((hmem j).mp hj).1.1 (e ▸ hi)⟩
  have many : 1 ≤ H.length ∧ (X.length = 6 → 2 ≤ H.length) := by
    have both : (B ++ V).Nodup := List.nodup_append.mpr
      ⟨nb,c.ny,fun i hi j hj e => c.disjoint p.tw i ((bmem i).mp hi).1.2 (e.symm ▸ hj)⟩
    have cap := six_wins_bound p.tw (List.nodup_nil (α := Fin n)) both (by simp) x (by
      intro i hi
      rcases List.mem_append.mp hi with ib|iv
      · obtain ⟨⟨_,iu⟩,iy⟩ := (bmem i).mp ib
        exact p.xy x p.hx i iy (.inr (fun e => yu (e ▸ iu)))
      exact c.cross x xu i iv)
    rw [List.length_append,p.same] at cap
    have := p.deg x
    have := c.size
    rcases shape with ⟨_,high⟩|⟨_,_⟩
    · have := high x p.hx
      omega
    omega
  let g := entries (rev T) (X ++ H)
  have first (i) (hi : i ∈ X) : g i + 2 + indeg T i ≤ k + X.length := by
    have cap := six_wins_bound p.t nd p.b.ny (by
      intro j hj
      exact (List.mem_append.mp hj).elim (p.b.disjoint p.t j) (fun e => ((hmem j).mp e).2))
      i (p.b.cross i hi)
    have := p.b.size
    unfold g
    omega
  have second (i) (hi : i ∈ H) : g i + 2 ≤ X.length := by
    obtain ⟨⟨ne,iu⟩,_⟩ := (hmem i).mp hi
    have cap := six_wins_bound p.t nd c.ny (by
      intro j hj
      exact (List.mem_append.mp hj).elim (p.miss c u hu uy xv j)
        (fun e => c.disjoint p.tw j ((hmem j).mp e).1.2)) i (old i iu ne)
    have := c.size
    have := p.deg i
    unfold g
    omega
  have cnt := internal_count (rev_tournament p.t) nd
  rw [List.map_append,List.sum_append,List.length_append] at cnt
  change 2*((X.map g).sum + (H.map g).sum) + _ = _ at cnt
  rcases shape with ⟨lx,high⟩|⟨lx,a,high⟩
  · have sx := (sum_cap X g 3 (fun i hi => by have := first i hi; have := high i hi; omega)).1
    have sh := (sum_cap H g 4 (fun i hi => by have := second i hi; omega)).1
    rw [lx] at sx cnt
    have l : H.length = 2 ∨ H.length = 3 ∨ H.length = 4 ∨ H.length = 5 := by omega
    rcases l with e|e|e|e <;> rw [e] at cnt <;> omega
  have sh := (sum_cap H g 3 (fun i hi => by have := second i hi; omega)).1
  have sum (L : List (Fin n)) (nl : L.Nodup) (sub : L ⊆ X) :
      (L.map g).sum ≤ 2*L.length + (if a ∈ L then 1 else 0) := by
    induction L with
    | nil => simp
    | cons i L ih =>
      obtain ⟨fresh,nl⟩ := List.nodup_cons.mp nl
      have le := ih nl (fun j h => sub (List.mem_cons_of_mem i h))
      have ix : i ∈ X := sub (by simp)
      have := first i ix
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.mem_cons]
      by_cases e : i = a
      · subst i
        have := p.deg a
        simp [fresh] at le ⊢
        omega
      have := high i ix e
      simp only [Ne.symm e,false_or]
      omega
  have sx := sum X p.b.nx (fun _ h => h)
  have extra : (if a ∈ X then 1 else 0) ≤ 1 := by split <;> decide
  rw [lx] at sx cnt
  have l : H.length = 1 ∨ H.length = 2 ∨ H.length = 3 ∨ H.length = 4 := by omega
  rcases l with e|e|e|e <;> rw [e] at cnt <;> omega

end Cycle
end Spanning.SixSide
