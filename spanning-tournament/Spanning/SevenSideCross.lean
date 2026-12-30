module

public import Spanning.SevenSide

@[expose] public section
namespace Spanning.SevenSide
open Classical
variable {n k : Nat} {T D W : Digraph n} {X Y U V H : List (Fin n)} {x y : Fin n}

private theorem scores (h m : Nat) (pos : m = h+1 ∨ 5 ≤ h) (lo : 3 ≤ m)
    (hi : m ≤ 7) (hm : h < m)
    (score : (7+h)*(7+h) ≤ 7+h+2*(35+(m-1)*h)) : m = 3 ∧ h = 2 := by
  have cases : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> omega

/-- A new small source from the first reversed arc has low internal
head score. At score four or higher the only remaining obstruction
is a triangle, whose two separator vertices certify exclusion. -/
theorem first (hk : 15 ≤ k) (t : Tournament T) (deg : ∀ i, k ≤ indeg T i)
    (b : Bad k T X Y) (f : Floor k 7 T) (eq : X.length = 7)
    (xx : x ∈ X) (hy : y ∈ Y) (c : Bad k (flip T x y) U V)
    (hu : y ∈ U) (hv : x ∈ V) (small : U.length ≤ 7) :
    entries T Y y ≤ k-7 ∧
    (4 ≤ entries T Y y → Tournament W → (∀ i, k ≤ indeg W i) → Floor k 3 W → Bad k W U V →
      (∀ i ∈ X, ∀ j, j ≠ y → W i j → T i j) → Excluded k T X Y x) := by
  have ft := (flip_spec (D := fun _ _ => True) t (fun _ _ _ => trivial)
    (x := x) (y := y) ⟨b.cross x xx y hy,trivial⟩).1
  let A := X.filter (fun i => decide (i ∈ U))
  let B := Y.filter (fun i => decide (i ∈ V))
  have xu : x ∉ U := fun h => c.disjoint ft x h hv
  have xy := b.disjoint t x xx
  have yx := b.dual.disjoint (rev_tournament t) y hy
  have ma (i) : i ∈ A ↔ i ∈ X ∧ i ∈ U := by simp [A]
  have mb (i) : i ∈ B ↔ i ∈ Y ∧ i ∈ V := by simp [B]
  have na : (x :: A).Nodup := List.nodup_cons.mpr
    ⟨fun h => xu ((ma x).mp h).2,b.nx.filter _⟩
  have nb : (x :: B).Nodup := List.nodup_cons.mpr
    ⟨fun h => xy ((mb x).mp h).1,b.ny.filter _⟩
  have ax : A.length < X.length := na.length_le_of_subset (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact xx
    · exact ((ma i).mp e).1)
  have bv : B.length < V.length := nb.length_le_of_subset (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact hv
    · exact ((mb i).mp e).2)
  have bounds : X.length + entries T Y y ≤ A.length + k ∧
      B.length + entries T Y y + 1 ≤ Y.length ∧
      Y.length + entries (rev T) X x ≤ B.length + k :=
    survive t b xx hy c hu hv
  have size := b.size
  have size' := c.size
  obtain ⟨P,H,np,nh,len,mp,mh⟩ := split_vertices (U.erase y) (· ∈ X) (c.nx.erase _)
  rw [List.length_erase_of_mem hu] at len
  have mh' (i) : i ∈ H ↔ (i ≠ y ∧ i ∈ U) ∧ i ∉ X := by rw [mh,c.nx.mem_erase_iff]
  have old (i) (hi : i ∈ U) (ne : i ≠ y) (j) (hj : j ∈ V) : T i j :=
    ((c.cross i hi j hj).resolve_left (fun e => ne e.1)).1
  have nd : (X ++ H).Nodup := List.nodup_append.mpr
    ⟨b.nx,nh,fun i hi j hj e => ((mh' j).mp hj).2 (e ▸ hi)⟩
  have bound (i) (hi : i ∈ X) : entries (rev T) (X ++ H) i + Y.length + indeg T i < n := by
    apply six_wins_bound t nd b.ny _ i (b.cross i hi)
    intro j hj
    rcases List.mem_append.mp hj with jx|jh
    · exact b.disjoint t j jx
    obtain ⟨⟨ne,ju⟩,_⟩ := (mh' j).mp jh
    exact fun jy => t.2 _ _ (old j ju ne x hv) (b.cross x xx j jy)
  have overlap_bound (pos : 0 < P.length) : entries T Y y + 1 ≤ H.length := by
    have pa : P.length ≤ A.length := np.length_le_of_subset (by
      intro i hi
      obtain ⟨h,ix⟩ := (mp i).mp hi
      exact (ma i).mpr ⟨ix,(c.nx.mem_erase_iff.mp h).2⟩)
    have first : A.length + Y.length + V.length + k ≤ n + B.length := by
      apply overlap (U := U) b f c.ny ⟨by change 0 < A.length; omega,by change A.length < 7; omega⟩
      intro j jx ju l lv
      exact old j ju (fun e => yx (e ▸ jx)) l lv
    omega
  have ap : A.length ≤ P.length := (List.Nodup.length_le_of_subset (b.nx.filter _)) (by
    intro i hi
    obtain ⟨ix,iu⟩ := (ma i).mp hi
    exact (mp i).mpr ⟨c.nx.mem_erase_iff.mpr ⟨fun e => yx (e ▸ ix),iu⟩,ix⟩)
  constructor
  · by_cases pos : 0 < P.length
    · have := overlap_bound pos
      omega
    omega
  intro q tw dw floor3 cw fixed
  have lo := lower tw dw cw
  have hc (i) (hi : i ∈ H) : entries (rev T) (X ++ H) i ≤ U.length-1 := by
    obtain ⟨⟨ne,iu⟩,_⟩ := (mh' i).mp hi
    have dis (j) (hj : j ∈ X ++ H) : j ∉ V.erase x := by
      intro jv
      obtain ⟨ne,jv'⟩ := c.ny.mem_erase_iff.mp jv
      rcases List.mem_append.mp hj with jx|jh
      · exact t.2 _ _ (b.cross j jx y hy)
          ((c.cross y hu j jv').resolve_left (fun e => ne e.2)).1
      exact c.disjoint ft j ((mh' j).mp jh).1.2 jv'
    have := six_wins_bound t nd (c.ny.erase x) dis i
      (fun j hj => old i iu ne j (c.ny.mem_erase_iff.mp hj).2)
    have := List.length_erase_of_mem hv
    have := deg i
    omega
  have xc (i) (hi : i ∈ X) : entries (rev T) (X ++ H) i ≤ 5 := by
    have := bound i hi
    have := deg i
    omega
  have cnt := internal_count (rev_tournament t) nd
  rw [List.map_append,List.sum_append,List.length_append,eq] at cnt
  have sx := (SixSide.sum_cap _ _ _ xc).1
  rw [eq] at sx
  have sh := (SixSide.sum_cap _ _ _ hc).1
  obtain ⟨three,two⟩ := scores H.length U.length (by
    by_cases pos : 0 < P.length
    · have := overlap_bound pos
      omega
    omega) lo small (by omega) (by omega)
  have none (i) (ix : i ∈ X) : i ∉ U := by
    intro iu
    have := List.length_pos_of_mem ((ma i).mpr ⟨ix,iu⟩)
    omega
  obtain ⟨L,nl,sub,_,len',all⟩ := seven_low tw dw cw (by rwa [three]) (by omega) (by omega)
  have full (i) (hi : i ∈ U) : i ∈ L := by
    apply Classical.byContradiction
    intro miss
    have le := (List.nodup_cons.mpr ⟨miss,nl⟩).length_le_of_subset (l₂ := U)
      (fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ hi) (fun e => sub e))
    rw [List.length_cons] at le
    specialize len' three
    omega
  have mate (i) (hi : i ∈ H) : Mate k T X Y x i := by
    obtain ⟨⟨ne,iu⟩,ix⟩ := (mh' i).mp hi
    have beat := old i iu ne x hv
    have dy := six_wins_bound t c.nx c.ny (fun j hj => c.disjoint ft j hj) i (old i iu ne)
    refine ⟨ix,fun iy => t.2 i x beat (b.cross x xx i iy),beat,?_,by omega⟩
    intro j jx jn
    have jv : j ∉ V := fun e => t.2 _ _ (b.cross j jx y hy)
      ((c.cross y hu j e).resolve_left (fun r => jn r.2)).1
    exact fixed j jx i ne ((all i (full i iu)).2.2 j (none j jx) jv)
  obtain ⟨i,j,eqh⟩ : ∃ i j, H = [i,j] := by
    cases H with
    | nil => simp at two
    | cons i h =>
      cases h with
      | nil => simp at two
      | cons j l =>
        simp at two
        exact ⟨i,j,by simp [two]⟩
  have diff : i ≠ j := by simpa [eqh] using nh
  exact ⟨i,j,diff,mate _ (by simp [eqh]),mate _ (by simp [eqh])⟩

end Spanning.SevenSide
