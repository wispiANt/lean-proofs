module

public import Spanning.SixSide
public import Spanning.SevenLow

@[expose] public section
namespace Spanning.SixSide
open Classical
variable {n k : Nat} {T : Digraph n} {X Y U V H : List (Fin n)} {x y : Fin n}

theorem sum_cap (L : List (Fin n)) (g : Fin n → Nat) (a : Nat)
    (cap : ∀ i ∈ L, g i ≤ a) :
    (L.map g).sum ≤ a*L.length ∧ ((L.map g).sum = a*L.length → ∀ i ∈ L, g i = a) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have := cap i (by simp)
    obtain ⟨le,eq⟩ := ih (fun j hj => cap j (List.mem_cons_of_mem i hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    refine ⟨by omega,?_⟩
    intro e j hj
    rcases List.mem_cons.mp hj with rfl|p
    · omega
    exact eq (by omega) _ p

/-- When the new side is a triangle, every member sees every deleted
vertex as a predecessor. Only x can lose to a separator member of U. -/
private theorem triangle (t : Tournament T) (ft : Tournament (flip T x y))
    (deg : ∀ i, k ≤ indeg (flip T x y) i) (b : Bad k T X Y)
    (c : Bad k (flip T x y) U V) (yu : y ∈ U) (hy : y ∈ Y)
    (nd : (X ++ H).Nodup) (hu : H ⊆ U) (outside : ∀ j ∈ X, j ∉ U)
    (floor3 : Floor k 3 (flip T x y))
    (small : U.length = 3) (lh : H.length = 2) :
    (H.map (entries (rev T) (X ++ H))).sum ≤ 3 := by
  have floor : Floor k U.length (flip T x y) := by rwa [small]
  obtain ⟨L,nl,sub,_,len,all⟩ := seven_low ft deg c floor (by omega) (by omega)
  have full (i) (hi : i ∈ U) : i ∈ L := by
    apply Classical.byContradiction
    intro miss
    have le := (List.nodup_cons.mpr ⟨miss,nl⟩).length_le_of_subset (l₂ := U)
      (fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ hi) (fun e => sub e))
    rw [List.length_cons] at le
    specialize len small
    omega
  have only (i) (hi : i ∈ H) (j) (jx : j ∈ X) (ij : T i j) : j = x := by
    by_cases ne : j = x
    · exact ne
    have ju := outside j jx
    have jv : j ∉ V := fun e => t.2 _ _ (b.cross j jx y hy)
      ((c.cross y yu j e).resolve_left (fun r => ne r.2)).1
    have ji := (all i (full i (hu hi))).2.2 j ju jv
    exact False.elim (t.2 _ _ ij ((ji.resolve_left
      (fun e => b.disjoint t y (e.1 ▸ jx) hy)).1))
  have row (i) (hi : i ∈ H) : entries (rev T) (X ++ H) i ≤ entries (rev T) H i + 1 := by
    unfold entries
    rw [← List.length_cons (a := x)]
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro j hj
    obtain ⟨mem,e⟩ := List.mem_filter.mp hj
    rcases List.mem_append.mp mem with jx|jh
    · exact List.mem_cons.mpr (.inl (only i hi j jx (of_decide_eq_true e)))
    exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨jh,e⟩))
  have sum (A : List (Fin n)) (sub : A ⊆ H) :
      (A.map (entries (rev T) (X ++ H))).sum ≤ (A.map (entries (rev T) H)).sum + A.length := by
    induction A with
    | nil => simp
    | cons i A ih =>
      have := row i (sub (by simp))
      have := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have := sum H (fun _ h => h)
  have cnt := internal_count (rev_tournament t) (List.nodup_append.mp nd).2.1
  rw [lh] at cnt
  omega

private theorem scores {a j : Nat} (t : Tournament T)
    (nd : (X ++ H).Nodup) (lx : X.length = 6) (xx : x ∈ X)
    (small : 3 ≤ j) (upper : j ≤ 6) (size : a+H.length+1 = j)
    (hc : ∀ i ∈ H, entries (rev T) (X ++ H) i ≤ j-1)
    (xc : ∀ i ∈ X, entries (rev T) (X ++ H) i ≤ 4)
    (special : entries (rev T) (X ++ H) x + a ≤ 5)
    (cases :
      ((0 < a → 4 ≤ H.length) ∧
        (a = 0 → j = 3 → H.length = 2 → (H.map (entries (rev T) (X ++ H))).sum ≤ 3)) ∨
      ((0 < a → 2 ≤ H.length) ∧ (∀ i ∈ X, entries (rev T) (X ++ H) i ≤ 3))) : False := by
  have cnt := internal_count (rev_tournament t) nd
  rw [List.map_append,List.sum_append,List.length_append,lx] at cnt
  have sh := (sum_cap _ _ _ hc).1
  have le : (H.map (entries (rev T) (X ++ H))).sum ≤ 5*H.length :=
    Nat.le_trans sh (Nat.mul_le_mul_right _ (by omega))
  rcases cases with ⟨many,tri⟩|⟨many,cap⟩
  · have sx := (sum_cap _ _ _ xc).1
    by_cases pos : 0 < a
    · specialize many pos
      rw [show H.length = 4 by omega] at cnt
      omega
    have l := show H.length = 2 ∨ H.length = 3 ∨ H.length = 4 ∨ H.length = 5 by omega
    rcases l with e|e|e|e
    · specialize tri (by omega) (by omega) e
      rw [e] at cnt
      omega
    · rw [e] at cnt sh
      omega
    · rw [e] at cnt sh
      omega
    rw [e] at cnt sh
    omega
  obtain ⟨sx,eq⟩ := sum_cap _ _ _ cap
  have l := show H.length = 2 ∨ H.length = 3 ∨ H.length = 4 ∨ H.length = 5 by omega
  rcases l with e|e|e|e
  · rw [e] at cnt sh
    specialize eq (by omega) x xx
    omega
  · rw [e] at cnt
    omega
  · rw [e] at cnt
    omega
  rw [e] at cnt
  omega

theorem cross (hk : 13 ≤ k) (hn : 3*k+1 ≤ n) (t : Tournament T)
    (deg : ∀ i, k ≤ indeg T i)
    (b : Bad k T X Y) (f : Floor k 6 T) (eq : X.length = 6)
    (xx : x ∈ X) (hy : y ∈ Y) (c : Bad k (flip T x y) U V)
    (hu : y ∈ U) (hv : x ∈ V) (lower : 3 ≤ U.length) (small : min U.length V.length ≤ 6)
    (cases : (3 ≤ entries T Y y ∧ (∀ i, k ≤ indeg (flip T x y) i) ∧ Floor k 3 (flip T x y)) ∨
      (1 ≤ entries T Y y ∧ (∀ i ∈ X, k < indeg T i))) : False := by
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
      apply overlap (U := U) b f c.ny ⟨by change 0 < A.length; omega,by change A.length < 6; omega⟩
      intro j jx ju l lv
      exact old j ju (fun e => yx (e ▸ jx)) l lv
    omega
  apply scores (a := P.length) t nd eq xx lower (by omega) (by omega)
  · intro i hi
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
  · intro i hi
    have := bound i hi
    have := deg i
    omega
  · let L := (X ++ H).filter fun j => decide (rev T j x)
    have lx (i) (hi : i ∈ L) : i ∈ X ∧ T x i := by
      obtain ⟨mem,e⟩ := List.mem_filter.mp hi
      have xi : T x i := of_decide_eq_true e
      refine ⟨?_,xi⟩
      apply (List.mem_append.mp mem).resolve_right
      intro ih
      obtain ⟨⟨ne,iu⟩,_⟩ := (mh' i).mp ih
      exact t.2 _ _ xi (old i iu ne x hv)
    have px (i) (hi : i ∈ P) : i ∈ X ∧ T i x := by
      obtain ⟨h,ix⟩ := (mp i).mp hi
      obtain ⟨ne,iu⟩ := c.nx.mem_erase_iff.mp h
      exact ⟨ix,old i iu ne x hv⟩
    have nl : (x :: (L ++ P)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨nd.filter _,np,?_⟩⟩
      · intro h
        exact t.1.1 x ((List.mem_append.mp h).elim (fun e => (lx x e).2) (fun e => (px x e).2))
      intro i hi j hj e
      exact t.2 x j (lx j (e ▸ hi)).2 (px j hj).2
    have le := nl.length_le_of_subset (l₂ := X) (by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|e
      · exact xx
      exact (List.mem_append.mp e).elim (fun h => (lx i h).1) (fun h => (px i h).1))
    rw [List.length_cons,List.length_append] at le
    change L.length + P.length ≤ 5
    omega
  rcases cases with ⟨q,deg',floor⟩|⟨q,deg'⟩
  · left
    refine ⟨fun p => by have := overlap_bound p; omega,?_⟩
    intro zero u h
    apply triangle t ft deg' b c hu hy nd (fun _ e => ((mh' _).mp e).1.2) _ floor u h
    intro i ix iu
    have := List.length_pos_of_mem ((mp i).mpr
      ⟨c.nx.mem_erase_iff.mpr ⟨fun e => yx (e ▸ ix),iu⟩,ix⟩)
    omega
  right
  refine ⟨fun p => by have := overlap_bound p; omega,?_⟩
  intro i hi
  have := bound i hi
  have := deg' i hi
  omega

end Spanning.SixSide
