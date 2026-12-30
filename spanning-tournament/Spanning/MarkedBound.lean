module

public import Spanning.Mark

@[expose] public section
namespace Spanning
open Classical
variable {n m k : Nat} {D : Digraph n} {x y : Fin n}

/-- Number of forced arcs incident with z, in both directions. -/
noncomputable def loadAt (D : Digraph n) (z : Fin n) :=
  indeg (rev (Forced D)) z + indeg (Forced D) z

theorem load_bound (hk : 1 ≤ k) (d : Semicomplete D) (h : Strong D (2*k-1)) (z : Fin n) :
    loadAt D z ≤ 2*(n-2*k) := by
  rw [show 2*k-1 = 2*(k-1)+1 by omega] at h
  have a := forced_bound (r := k-1) d h z
  have b : indeg (rev (Forced D)) z ≤ n-(2*(k-1)+2) :=
    forced_bound (D := rev D) (r := k-1) ⟨d.1,fun i j ne => (d.2 i j ne).symm⟩
      (rev_strong h) z
  unfold loadAt
  omega

private theorem restricted_count (G : Digraph n) (f : Fin m → Fin n) (ne : x ≠ y)
    (avoid : ∀ i, f i ≠ x ∧ f i ≠ y) (inj : ∀ i j, f i = f j → i = j) (i : Fin m) :
    let a := indeg (fun u v => G (f u) (f v)) i
    a ≤ indeg G (f i) ∧ (G x (f i) ∧ G y (f i) → a + 2 ≤ indeg G (f i)) := by
  let L := (List.finRange m).filter fun j => decide (G (f j) (f i))
  let P := (List.finRange n).filter fun j => decide (G j (f i))
  have nd : L.Nodup := (List.nodup_finRange _).filter _
  have simple : (L.map f).Nodup := nd.map f (fun a b ab e => ab (inj a b e))
  have sub : L.map f ⊆ P := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hj).2⟩
  have fresh (z) (hz : z ∈ L.map f) : z ≠ x ∧ z ≠ y := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact avoid j
  have nx : x ∉ L.map f := fun e => (fresh x e).1 rfl
  have ny : y ∉ L.map f := fun e => (fresh y e).2 rfl
  have all : (x :: y :: L.map f).Nodup := by simp [ne,nx,ny,simple]
  dsimp only
  rw [indeg_eq_filter,indeg_eq_filter]
  change L.length ≤ P.length ∧ (_ → L.length + 2 ≤ P.length)
  constructor
  · simpa only [List.length_map] using simple.length_le_of_subset sub
  rintro ⟨ex,ey⟩
  have more : x :: y :: L.map f ⊆ P := by
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl|rfl|e
    · exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ex⟩
    · exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ey⟩
    · exact sub e
  simpa only [List.length_cons,List.length_map] using all.length_le_of_subset more

/-- Deleting two vertices sharing a forced neighbor removes at least
two incident forced arcs at this neighbor. -/
theorem load_drop (f : Fin m → Fin n) (ne : x ≠ y)
    (avoid : ∀ i, f i ≠ x ∧ f i ≠ y) (inj : ∀ i j, f i = f j → i = j) (i : Fin m)
    (share : (Forced D x (f i) ∧ Forced D y (f i)) ∨
      (Forced D (f i) x ∧ Forced D (f i) y)) :
    loadAt (fun u v => D (f u) (f v)) i + 2 ≤ loadAt D (f i) := by
  obtain ⟨a,ax⟩ := restricted_count (Forced D) f ne avoid inj i
  obtain ⟨b,bx⟩ := restricted_count (rev (Forced D)) f ne avoid inj i
  unfold loadAt
  rcases share with e|e
  · rw [Nat.add_assoc]
    exact Nat.add_le_add b (ax e)
  · rw [Nat.add_right_comm]
    exact Nat.add_le_add (bx e) a

end Spanning
