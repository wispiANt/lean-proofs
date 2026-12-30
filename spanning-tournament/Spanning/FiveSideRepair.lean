module

public import Spanning.FiveSideLow
public import Spanning.DegreeFloor
public import Spanning.Survive
public import Spanning.Overlap

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y U V : List (Fin n)}

theorem five_wins_bound (t : Tournament T) (nx : X.Nodup) (ny : Y.Nodup)
    (dis : ∀ i ∈ X, i ∉ Y) (x : Fin n) (win : ∀ i ∈ Y, T x i) :
    entries (rev T) X x + Y.length + indeg T x < n := by
  let P := X.filter fun z => decide (rev T z x)
  have nd : (P ++ Y).Nodup := List.nodup_append.mpr
    ⟨nx.filter _,ny,fun i hi j hj eq => dis i (List.mem_filter.mp hi).1 (eq.symm ▸ hj)⟩
  have sub : P ++ Y ⊆ (List.finRange n).filter fun z => decide (rev T z x) := by
    intro i hi
    refine List.mem_filter.mpr ⟨List.mem_finRange i,?_⟩
    rcases List.mem_append.mp hi with p|q
    · exact (List.mem_filter.mp p).2
    · exact decide_eq_true (win i q)
  have le : entries (rev T) X x + Y.length ≤ indeg (rev T) x := by
    rw [indeg_eq_filter]
    have := nd.length_le_of_subset sub
    rw [List.length_append] at this
    exact this
  have := indeg_add_rev t x
  have := x.isLt
  omega

theorem five_uniform_core (hk : 11 ≤ k) (hn : 3*k+3 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (_f : Floor k 5 T) (eq : X.length = 5)
    (low : ¬ ∃ x ∈ X, indeg T x = k) :
    (∀ z, z ∉ X → z ∉ Y → ∀ x ∈ X, T z x) ∧ ∀ x ∈ X, indeg T x = k+1 := by
  have size := b.size
  have deg (i) (hi : i ∈ X) : k < indeg T i := by
    have := minimum_indeg (k := k) (by omega) (by omega) d h m i
    have ne : indeg T i ≠ k := fun e => low ⟨i,hi,e⟩
    omega
  have bound (i) (hi : i ∈ X) :=
    five_wins_bound m.1 b.nx b.ny (b.disjoint m.1) i (b.cross i hi)
  have reg := (score_limit (g := 2) (rev_tournament m.1) b.nx
    (fun i hi => by have := deg i hi; have := bound i hi; omega)).2 eq
  constructor
  · intro z zx zy i hi
    apply (m.1.1.2 z i (fun e => zx (e.symm ▸ hi))).resolve_right
    intro iz
    have := five_wins_bound m.1 b.nx (List.nodup_cons.mpr ⟨zy,b.ny⟩)
      (fun j hj => by simp [b.disjoint m.1 j hj, show j ≠ z from fun e => zx (e ▸ hj)]) i
      (fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ iz) (b.cross i hi j))
    rw [List.length_cons] at this
    have := reg i hi
    have := deg i hi
    omega
  intro i hi
  have := bound i hi
  have := reg i hi
  have := deg i hi
  omega

theorem five_uniform (hk : 11 ≤ k) (_hi : k ≤ 13) (hn : 3*k+3 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (_f : Floor k 5 T) (eq : X.length = 5)
    (low : ¬ ∃ x ∈ X, indeg T x = k) :
    (∀ z, z ∉ X → z ∉ Y → ∀ x ∈ X, T z x) ∧ ∀ x ∈ X, indeg T x = k+1 := by
  exact five_uniform_core hk hn d h m b _f eq low

private theorem combined_scores {g : Nat} {H : List (Fin n)} (t : Tournament T)
    (nd : (X ++ H).Nodup) (lx : X.length = 5) (lh : 2 ≤ H.length) (uh : H.length ≤ 4)
    (ug : g ≤ 4) (two : H.length = 2 → g ≤ 2)
    (first : ∀ i ∈ X, entries (rev T) (X ++ H) i ≤ 3)
    (second : ∀ i ∈ H, entries (rev T) (X ++ H) i ≤ g) : False := by
  have sum (A : List (Fin n)) (g : Nat) (cap : ∀ i ∈ A, entries (rev T) (X ++ H) i ≤ g) :
      (A.map (entries (rev T) (X ++ H))).sum ≤ g*A.length := by
    induction A with
    | nil => simp
    | cons i L ih =>
      have := cap i (by simp)
      have := ih (fun j hj => cap j (List.mem_cons_of_mem i hj))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have sx := sum X 3 first
  have sh := sum H g second
  have cnt := internal_count (rev_tournament t) nd
  rw [List.map_append,List.sum_append,List.length_append,lx] at cnt
  rcases (show H.length = 2 ∨ H.length = 3 ∨ H.length = 4 by omega) with e|e|e <;>
    rw [e] at cnt sh <;> simp only [Nat.mul_succ,Nat.mul_zero] at sh <;> omega

theorem stable_five_local {x y : Fin n} (hk : 11 ≤ k) (hn : 3*k+3 ≤ n)
    (t : Tournament T) (ft : Tournament (flip T x y))
    (deg : ∀ i, k ≤ indeg T i) (lower : 3 ≤ U.length)
    (b : Bad k T X Y) (f : Floor k 5 T) (eq : X.length = 5)
    (xx : x ∈ X) (hy : y ∈ Y) (q : 2 ≤ entries T Y y)
    (c : Bad k (flip T x y) U V) (small : min U.length V.length ≤ 5) :
    Bad k T U V := by
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro u hu v hv
  rcases c.cross u hu v hv with ⟨uy,vx⟩|old
  case inr => exact old.1
  exfalso
  subst u v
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
  obtain ⟨P,H,np,nh,part,mp,mh⟩ :=
    split_vertices (U.erase y) (· ∈ X) (c.nx.erase _)
  have len := List.length_erase_of_mem hu
  have pa : P.length ≤ A.length := by
    apply np.length_le_of_subset
    intro i hi
    obtain ⟨ie,ix⟩ := (mp i).mp hi
    exact (ma i).mpr ⟨ix,(c.nx.mem_erase_iff.mp ie).2⟩
  have many : 2 ≤ H.length ∧ (H.length = 2 → U.length ≤ 3) := by
    by_cases pos : 0 < A.length
    · have first : A.length + Y.length + V.length + k ≤ n + B.length := by
        apply overlap (U := U) b f c.ny ⟨pos,by change A.length < 5; omega⟩
        intro j jx ju l lv
        exact ((c.cross j ju l lv).resolve_left (fun e => yx (e.1 ▸ jx))).1
      omega
    omega
  have hu' (i) (hi : i ∈ H) := c.nx.mem_erase_iff.mp ((mh i).mp hi).1
  have old (i) (hi : i ∈ H) (j) (hj : j ∈ V) : T i j :=
    ((c.cross i (hu' i hi).2 j hj).resolve_left (fun e => (hu' i hi).1 e.1)).1
  have nd : (X ++ H).Nodup := List.nodup_append.mpr
    ⟨b.nx,nh,fun i hi j hj e => ((mh j).mp hj).2 (e ▸ hi)⟩
  apply combined_scores (g := U.length-1) t nd eq many.1 (by omega) (by omega) (by omega)
  · intro i hi
    have dis (j) (hj : j ∈ X ++ H) : j ∉ Y := by
      rcases List.mem_append.mp hj with jx|jh
      · exact b.disjoint t j jx
      exact fun jy => t.2 _ _ (old j jh x hv) (b.cross x xx j jy)
    have := five_wins_bound t nd b.ny dis i (b.cross i hi)
    have := deg i
    omega
  intro i hi
  have dis (j) (hj : j ∈ X ++ H) : j ∉ V.erase x := by
    intro jv
    obtain ⟨ne,jv'⟩ := c.ny.mem_erase_iff.mp jv
    rcases List.mem_append.mp hj with jx|jh
    · exact t.2 _ _ (b.cross j jx y hy)
        ((c.cross y hu j jv').resolve_left (fun e => ne e.2)).1
    exact c.disjoint ft j (hu' j jh).2 jv'
  have := five_wins_bound t nd (c.ny.erase x) dis i
    (fun j hj => old i hi j (c.ny.mem_erase_iff.mp hj).2)
  have := List.length_erase_of_mem hv
  have := deg i
  omega

theorem stable_five {x y : Fin n} (hk : 11 ≤ k) (hn : 3*k+3 ≤ n)
    (t : Tournament T) (ft : Tournament (flip T x y))
    (deg : ∀ i, k ≤ indeg T i) (floor : Floor k 3 (flip T x y))
    (b : Bad k T X Y) (f : Floor k 5 T) (eq : X.length = 5)
    (xx : x ∈ X) (hy : y ∈ Y) (q : 2 ≤ entries T Y y)
    (c : Bad k (flip T x y) U V) (small : min U.length V.length ≤ 5) :
    Bad k T U V := by
  exact stable_five_local hk hn t ft deg (floor _ _ c).1 b f eq xx hy q c small

theorem five_side_repair (hk : 11 ≤ k) (hi : k ≤ 13) (hn : 3*k+3 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (f : Floor k 5 T) (eq : X.length = 5)
    (low : ∃ x ∈ X, indeg T x = k) :
    ∃ V : Digraph n, Minimum V D ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ 5 → Bad k T P Q := by
  obtain ⟨x,hx,dx,y,hy,e,q,dy⟩ := five_side_low hk hi hn d h m b f eq low
  have arc : Flex T D x y := ⟨b.cross x hx y hy,e⟩
  obtain ⟨t,s,tr,_⟩ := flip_spec m.1 m.2.1 arc
  have cost := transfer_potential tr
  have best : Minimum (flip T x y) D := by
    refine ⟨t,s,?_⟩
    intro U tu su
    have := m.2.2 U tu su
    omega
  have floor := floor_of_degree (k := k) (l := 0) t
    (minimum_semidegree (k := k) (by omega) (by omega) d h best)
  have deg := minimum_indeg (k := k) (by omega) (by omega) d h m
  exact ⟨_,best,fun c => t.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),
    fun _ _ => stable_five hk hn m.1 t deg floor b f eq hx hy (by omega)⟩

end Spanning
