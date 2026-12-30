module

public import Spanning.MarkedMiddle
public import Spanning.SixSide

@[expose] public section
namespace Spanning.PairTwo
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y U V : List (Fin n)} {x y : Fin n}

/-- Caps apply to all short source sides, including cuts with slack. -/
def Cap (T : Digraph n) (k lim c : Nat) : Prop :=
  ∀ U V, Bad k T U V → U.length ≤ lim →
    ∀ i ∈ U, entries (rev T) U i + c ≤ U.length

/-- The stronger head threshold also eliminates larger new cuts. -/
theorem safe_all (t : Tournament T) (b : Bad k T X Y) (f : Floor k X.length T)
    (hx : x ∈ X) (hy : y ∈ Y) (p : k < Y.length + entries (rev T) X x)
    (q : k < X.length + entries T Y y) (extra : Y.length ≤ X.length + entries T Y y)
    (c : Bad k (flip T x y) U V) : Bad k T U V := by
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro u hu v hv
  rcases c.cross u hu v hv with ⟨uy,vx⟩|old
  case inr => exact old.1
  exfalso
  subst u v
  let A := X.filter (fun i => decide (i ∈ U))
  let B := Y.filter (fun i => decide (i ∈ V))
  have ft := (flip_spec (D := fun _ _ => True) t (fun _ _ _ => trivial)
    (x := x) (y := y) ⟨b.cross x hx y hy,trivial⟩).1
  have xu : x ∉ U := fun h => c.disjoint ft x h hv
  have xy := b.disjoint t x hx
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
    · exact hx
    · exact ((ma i).mp e).1)
  have bv : B.length < V.length := nb.length_le_of_subset (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact hv
    · exact ((mb i).mp e).2)
  have bounds : X.length + entries T Y y ≤ A.length + k ∧
      B.length + entries T Y y + 1 ≤ Y.length ∧
      Y.length + entries (rev T) X x ≤ B.length + k :=
    survive t b hx hy c hu hv
  have size := b.size
  have size' := c.size
  have first : A.length + Y.length + V.length + k ≤ n + B.length := by
    apply overlap (U := U) b f c.ny
    · change 0 < A.length ∧ A.length < X.length
      omega
    intro i ix iu j jv
    exact ((c.cross i iu j jv).resolve_left (fun e => yx (e.1 ▸ ix))).1
  have second : B.length + X.length + U.length + k ≤ n + A.length := by
    apply overlap (U := V) b.dual f.dual c.nx
    · change 0 < B.length ∧ B.length < X.length
      omega
    intro i iy iv j ju
    exact ((c.cross j ju i iv).resolve_left (fun e => xy (e.2 ▸ iy))).1
  omega

/-- If two source sides meet, their union beats the intersection of the
opposite sides. Trim the latter to a full cut to use the old floor. -/
private theorem source (b : Bad k T X Y) (f : Floor k X.length T)
    (c : Bad k T U V) (hx : x ∈ X) (xu : x ∈ U)
    (room : X.length + U.length ≤ n+1-k) :
    X.length ≤ (X.filter (fun i => decide (i ∈ U))).length ∨
      2*X.length + U.length + k ≤ n+1+(X.filter (fun i => decide (i ∈ U))).length := by
  let A := X.filter (fun i => decide (i ∈ U))
  let B := Y.filter (fun i => decide (i ∈ V))
  let L := X.filter (fun i => decide (i ∉ U))
  have pos : 0 < A.length := List.length_pos_of_mem (a := x) (by simp [A,hx,xu])
  apply Classical.or_iff_not_imp_left.mpr
  intro lt
  have count : A.length + Y.length + V.length + k ≤ n + B.length :=
    overlap (U := U) b f c.ny ⟨pos,Nat.lt_of_not_ge lt⟩ (fun i _ iu => c.cross i iu)
  have split (P : List (Fin n)) :
      (P.filter (fun i => decide (i ∈ U))).length +
      (P.filter (fun i => decide (i ∉ U))).length = P.length := by
    induction P with
    | nil => rfl
    | cons i P ih => by_cases e : i ∈ U <;> simp [e] at * <;> omega
  have len : A.length + L.length = X.length := split X
  have nd : (L ++ U).Nodup := List.nodup_append.mpr
    ⟨b.nx.filter _,c.nx,fun i hi j hj e => of_decide_eq_true (List.mem_filter.mp hi).2 (e.symm ▸ hj)⟩
  have := b.size
  have := c.size
  have := b.lx
  have := c.lx
  let d := n+1-k-(L ++ U).length
  have ld : (L ++ U).length + d + k = n+1 ∧ 0 < d ∧ d ≤ B.length := by
    unfold d
    rw [List.length_append]
    omega
  have cut : Bad k T (L ++ U) (B.take d) := by
    have l : (B.take d).length = d := by simp [ld.2.2]
    refine ⟨nd,(b.ny.filter _).take,by rw [List.length_append]; omega,by omega,by omega,?_⟩
    intro i hi j hj
    obtain ⟨jy,jv⟩ := List.mem_filter.mp (List.mem_of_mem_take hj)
    rcases List.mem_append.mp hi with il|iu
    · exact b.cross i (List.mem_filter.mp il).1 j jy
    exact c.cross i iu j (of_decide_eq_true jv)
  have ge := (f _ _ cut).2
  rw [List.length_take] at ge
  rw [List.length_append] at ld
  change 2*X.length + U.length + k ≤ n+1+A.length
  omega

private theorem sink (t : Tournament T) (b : Bad k T X Y) (f : Floor k X.length T)
    (c : Bad k T U V) (hx : x ∈ X) (hy : y ∈ Y) (xv : x ∈ V) (yv : y ∈ V)
    (q : k < X.length + entries T Y y) (deg : k ≤ indeg (rev T) y)
    (room : n ≤ U.length + 2*k) :
    X.length ≤ (Y.filter (fun i => decide (i ∈ V))).length := by
  let A := X.filter (fun i => decide (i ∈ U))
  let B := Y.filter (fun i => decide (i ∈ V))
  have pos : 0 < B.length := List.length_pos_of_mem (a := y) (by simp [B,hy,yv])
  apply Nat.le_of_not_lt
  intro short
  have cnt : B.length + X.length + U.length + k ≤ n + A.length :=
    overlap (U := V) b.dual f.dual c.nx ⟨pos,short⟩ (fun i _ iv j ju => c.cross j ju i iv)
  have xu : x ∉ U := fun e => c.disjoint t x e xv
  have sm : A.length < X.length := by
    have nd : (x :: A).Nodup := List.nodup_cons.mpr ⟨by simp [A,xu],b.nx.filter _⟩
    exact nd.length_le_of_subset (fun i hi => (List.mem_cons.mp hi).elim
      (fun e => e.symm ▸ hx) (fun e => (List.mem_filter.mp e).1))
  have dis (i) (ix : i ∈ X) : i ∉ U := by
    intro iu
    have p : 0 < A.length := List.length_pos_of_mem (a := i) (by simp [A,ix,iu])
    have le : A.length + Y.length + V.length + k ≤ n + B.length :=
      overlap (U := U) b f c.ny ⟨p,sm⟩ (fun j _ ju => c.cross j ju)
    have := b.size
    have := c.size
    omega
  have both : (X ++ U).Nodup := List.nodup_append.mpr
    ⟨b.nx,c.nx,fun i hi j hj e => dis i hi (e.symm ▸ hj)⟩
  have wins := six_wins_bound (rev_tournament t) b.ny both (by
    intro i iy hi
    rcases List.mem_append.mp hi with ix|iu
    · exact b.disjoint t _ ix iy
    exact t.2 _ _ (b.cross x hx _ iy) (c.cross _ iu x xv)) y (by
      intro i hi
      exact (List.mem_append.mp hi).elim (fun ix => b.cross i ix _ hy)
        (fun iu => c.cross i iu _ yv))
  rw [List.length_append] at wins
  change entries T Y y + (X.length + U.length) + indeg (rev T) y < n at wins
  omega

private theorem keep {c : Nat} (t : Tournament T) (nd : U.Nodup)
    (old : ∀ i ∈ U, entries (rev T) U i + c ≤ U.length)
    (many : x ∈ U → y ∈ U → ∃ A : List (Fin n), A.Nodup ∧ A ⊆ U ∧ c ≤ A.length ∧
      x ∈ A ∧ ∀ i ∈ A, T i y) :
    ∀ i ∈ U, entries (rev (flip T x y)) U i + c ≤ U.length := by
  intro i hi
  let P := U.filter fun j => decide (rev (flip T x y) j i)
  have mem (j) : j ∈ P ↔ j ∈ U ∧ flip T x y i j := by simp only [P,List.mem_filter,decide_eq_true_eq]; rfl
  have np : P.Nodup := nd.filter _
  change P.length + c ≤ U.length
  by_cases pair : x ∈ U ∧ i = y
  · obtain ⟨xu,e⟩ := pair
    subst y
    obtain ⟨A,na,sub,len,xa,wins⟩ := many xu hi
    have nd' : (P ++ A.erase x).Nodup := by
      refine List.nodup_append.mpr ⟨np,na.erase _,?_⟩
      intro j hj l hl e
      subst l
      obtain ⟨ne,ja⟩ := na.mem_erase_iff.mp hl
      exact t.2 _ _ (wins j ja) ((((mem j).mp hj).2.resolve_left (fun q => ne q.2)).1)
    have ne : i ∉ P ++ A.erase x := by
      intro h
      rcases List.mem_append.mp h with e|e
      · rcases ((mem i).mp e).2 with q|q
        · exact t.1.1 _ (wins _ (q.2.symm ▸ xa))
        exact t.1.1 _ q.1
      exact t.1.1 _ (wins _ (List.mem_of_mem_erase e))
    have le := (List.nodup_cons.mpr ⟨ne,nd'⟩).length_le_of_subset (l₂ := U) (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact hi
      exact (List.mem_append.mp h).elim (fun e => ((mem j).mp e).1)
        (fun e => sub (List.mem_of_mem_erase e)))
    rw [List.length_cons,List.length_append,List.length_erase_of_mem xa] at le
    omega
  have le : P.length ≤ entries (rev T) U i := by
    apply np.length_le_of_subset
    intro j hj
    obtain ⟨ju,e⟩ := (mem j).mp hj
    exact List.mem_filter.mpr ⟨ju,decide_eq_true (e.resolve_left
      (fun q => pair ⟨q.2 ▸ ju,q.1⟩)).1⟩
  have := old i hi
  omega

theorem keep_caps {lim c : Nat} (t : Tournament T) (b : Bad k T X Y)
    (f : Floor k X.length T) (hx : x ∈ X) (hy : y ∈ Y)
    (q : k < X.length + entries T Y y) (deg : k ≤ indeg (rev T) y)
    (size : 2*lim ≤ n+1-k) (low : c ≤ X.length)
    (room : n ≤ X.length + 2*k)
    (left : Cap T k lim c) (right : Cap (rev T) k lim c)
    (safe : ∀ U V, Bad k (flip T x y) U V → Bad k T U V) :
    Cap (flip T x y) k lim c ∧ Cap (rev (flip T x y)) k lim c := by
  constructor
  · intro U V cu lu
    have old := safe _ _ cu
    have le := (f _ _ old).1
    apply keep t cu.nx (left U V old lu)
    intro xu yu
    have ge : X.length ≤ (X.filter (fun i => decide (i ∈ U))).length := by
      apply Nat.le_of_not_gt
      intro lt
      have ge := (source b f old hx xu (by omega)).resolve_left (Nat.not_le_of_gt lt)
      have pos : 0 < (X.filter (fun i => decide (i ∈ U))).length :=
        List.length_pos_of_mem (a := x) (by simp [hx,xu])
      have over := overlap (U := U) b f old.ny ⟨pos,lt⟩ (fun i _ iu => old.cross i iu)
      let B := Y.filter (fun i => decide (i ∈ V))
      let A := Y.filter (fun i => decide (T i y))
      have nd : (B ++ A).Nodup := by
        refine List.nodup_append.mpr ⟨b.ny.filter _,b.ny.filter _,?_⟩
        intro i hi j hj eq
        subst j
        exact t.2 y i (old.cross _ yu _ (of_decide_eq_true (List.mem_filter.mp hi).2))
          (of_decide_eq_true (List.mem_filter.mp hj).2)
      have len := nd.length_le_of_subset (l₂ := Y) (by
        intro i hi
        exact (List.mem_append.mp hi).elim (fun e => (List.mem_filter.mp e).1)
          (fun e => (List.mem_filter.mp e).1))
      rw [List.length_append] at len
      change (Y.filter (fun i => decide (i ∈ V))).length + entries T Y y ≤ Y.length at len
      have := old.size
      omega
    refine ⟨X.filter (fun i => decide (i ∈ U)),b.nx.filter _,?_,by omega,
      by simp [hx,xu],?_⟩
    · exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    exact fun i hi => b.cross i (List.mem_filter.mp hi).1 y hy
  intro V U cv lv
  have old := safe _ _ cv.dual
  have le := (f _ _ old).1
  have flip_rev : rev (flip T x y) = flip (rev T) y x := by
    funext i j
    simp [flip,rev,and_comm]
  rw [flip_rev]
  apply keep (rev_tournament t) cv.nx (right V U old.dual lv)
  intro yv xv
  have ge := sink t b f old hx hy xv yv q deg (by omega)
  refine ⟨Y.filter (fun i => decide (i ∈ V)),b.ny.filter _,?_,by omega,
    by simp [hy,yv],?_⟩
  · exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  exact fun i hi => b.cross x hx i (List.mem_filter.mp hi).1

end Spanning.PairTwo
