module

public import Spanning.SevenMass
public import Spanning.SevenCover
public import Spanning.SevenExterior
public import Spanning.SelectEdge

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T D : Digraph n} {X Y L : List (Fin n)}

/-- The source and the internal predecessors account for distinct arcs.
In the equality case every vertex outside both sides loses to y. -/
private theorem counted (t : Tournament T) (b : Bad 7 T X Y) (y) (hy : y ∈ Y) :
    X.length + entries T Y y ≤ indeg T y ∧
      (X.length + entries T Y y = indeg T y → ∀ z, z ∉ X → z ∉ Y → T y z) := by
  let P := Y.filter fun u => decide (T u y)
  let Q := (List.finRange n).filter fun u => decide (T u y)
  have mem (u) : u ∈ P ↔ u ∈ Y ∧ T u y := by simp [P]
  have pred (u) : u ∈ Q ↔ T u y := by simp [Q,List.mem_finRange]
  have len : Q.length = indeg T y := (indeg_eq_filter T y).symm
  have nd : (X ++ P).Nodup := by
    refine List.nodup_append.mpr ⟨b.nx,b.ny.filter _,?_⟩
    intro i ix j jp eq
    subst j
    exact b.disjoint t i ix ((mem i).mp jp).1
  have sub : X ++ P ⊆ Q := by
    intro i hi
    apply (pred i).mpr
    rcases List.mem_append.mp hi with x|p
    · exact b.cross i x y hy
    · exact ((mem i).mp p).2
  change X.length + P.length ≤ indeg T y ∧
      (X.length + P.length = indeg T y → ∀ z, z ∉ X → z ∉ Y → T y z)
  rw [← List.length_append,← len]
  refine ⟨nd.length_le_of_subset sub,?_⟩
  intro eq z zx zy
  apply (t.1.2 y z (fun e => zy (e ▸ hy))).resolve_right
  intro e
  have fresh : z ∉ X ++ P := by simp [zx,mem,zy]
  have ext : z :: (X ++ P) ⊆ Q := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|r
    · exact (pred _).mpr e
    · exact sub r
  have le := (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset ext
  rw [List.length_cons,eq] at le
  omega

private theorem outside_length {C : List (Fin n)} (t : Tournament T) (b : Bad 7 T X Y)
    (nc : C.Nodup) (out : ∀ z ∈ C, z ∉ X ∧ z ∉ Y) : C.length ≤ 6 := by
  have nd : ((X ++ Y) ++ C).Nodup := by
    refine List.nodup_append.mpr ⟨b.nd t,nc,?_⟩
    intro i hi j hj eq
    subst j
    exact (List.mem_append.mp hi).elim (out i hj).1 (out i hj).2
  have le := nd.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
  simp only [List.length_append,List.length_finRange] at le
  have := b.size
  omega

/-- Close the low vertices under flexible paths. If no usable head has
indegree eight, the internal and external counts force incompatible sizes
for the part of the closure outside the two sides. -/
theorem seven_hit (d : Semicomplete D) (h : Strong D 13) (m : Minimum T D)
    (b : Bad 7 T X Y) (a : 3 ≤ X.length) (u : X.length ≤ 4) (big : 14 ≤ Y.length)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 2 ≤ L.length) (tri : X.length = 3 → 3 ≤ L.length)
    (low : ∀ x ∈ L, indeg T x = 7) :
    ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = 8 := by
  apply Classical.byContradiction
  intro none
  let R := (List.finRange n).filter fun i => decide (∃ x ∈ L, Reach (Flex T D) [] x i)
  have nr : R.Nodup := (List.nodup_finRange n).filter _
  have mr (i) : i ∈ R ↔ ∃ x ∈ L, Reach (Flex T D) [] x i := by simp [R,List.mem_finRange]
  have lr : L ⊆ R := fun x hx => (mr x).mpr ⟨x,hx,.refl (by simp)⟩
  have closed (i) (hi : i ∈ R) (j) (ij : Flex T D i j) : j ∈ R := by
    obtain ⟨x,hx,p⟩ := (mr i).mp hi
    exact (mr j).mpr ⟨x,hx,.step p ij (by simp)⟩
  have bound (i) (hi : i ∈ R) : indeg T i ≤ 8 := by
    obtain ⟨x,hx,p⟩ := (mr i).mp hi
    have := reachable_bound m p
    rw [low x hx] at this
    exact this
  obtain ⟨A,W,na,nw,law,ma,mw⟩ := split_vertices R (· ∈ X) nr
  obtain ⟨B,C,nb,nc,lbc,mb',mc⟩ := split_vertices W (· ∈ Y) nw
  have mb (i) : i ∈ B ↔ i ∈ R ∧ i ∈ Y := by
    rw [mb',mw]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,fun ix => b.disjoint m.1 i ix e.2⟩,e.2⟩⟩
  have out (i) (hi : i ∈ C) : i ∉ X ∧ i ∉ Y :=
    ⟨((mw i).mp ((mc i).mp hi).1).2,((mc i).mp hi).2⟩
  have cr : C ⊆ R := fun i hi => ((mw i).mp ((mc i).mp hi).1).1
  have la : L.length ≤ A.length :=
    nl.length_le_of_subset (fun x hx => (ma x).mpr ⟨lr hx,sub hx⟩)
  have by' : B ⊆ Y := fun i hi => ((mb i).mp hi).2
  obtain ⟨F,nf,lf,avail⟩ := available m.1 h b nl sub (by omega)
  have fb : F ⊆ B := by
    intro i hi
    obtain ⟨iy,x,xl,e⟩ := avail i hi
    exact (mb i).mpr ⟨closed x (lr xl) i ⟨b.cross x (sub xl) i iy,e⟩,iy⟩
  have cap (i) (hi : i ∈ B) : X.length + entries T Y i ≤ 8 :=
    Nat.le_trans (counted m.1 b i (by' hi)).1 (bound i ((mb i).mp hi).1)
  have strict (i) (hi : i ∈ F) (two : 2 ≤ entries T Y i) : indeg T i ≤ 7 := by
    obtain ⟨iy,x,xl,e⟩ := avail i hi
    have ne : indeg T i ≠ 8 := fun eq => none ⟨x,xl,i,iy,e,two,eq⟩
    have := bound i ((mb i).mp (fb hi)).1
    omega
  have lower (i) (hi : i ∈ F) : X.length + entries T Y i ≤ 7 := by
    by_cases two : 2 ≤ entries T Y i
    · exact Nat.le_trans (counted m.1 b i (avail i hi).1).1 (strict i hi two)
    omega
  obtain ⟨H,nh,hb,hit,cover⟩ := seven_cover h m b nr closed na nb ma mb (by omega) big
  obtain ⟨sizes,tight⟩ := seven_mass m.1 nb nf nh by' fb hb
    (a := X.length) (by omega) cap lower hit (by omega)
  have beat (i) (hi : i ∈ F) (z) (hz : z ∈ C) : T i z := by
    obtain ⟨le,eq⟩ := counted m.1 b i (avail i hi).1
    have := tight i hi
    have := strict i hi (by omega)
    exact eq (by omega) z (out z hz).1 (out z hz).2
  have maxF := nf.length_le_of_subset fb
  have maxC := outside_length m.1 b nc out
  have fr : F ⊆ R := fun i hi => ((mb i).mp (fb hi)).1
  exact seven_exterior d h m nr nf nc fr cr closed bound beat (by omega)

end Spanning
