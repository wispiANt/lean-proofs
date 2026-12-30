module

public import Spanning.Descent

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T : Digraph n} {X Y U V : List (Fin n)} {x y : Fin n}

/-- A new small cut after reversing x → y has no surviving old source
vertex on its source side. Both overlap inequalities are needed when the
old sink is short. -/
private theorem general_no_intersection (t : Tournament T) (b : Bad k T X Y) (f : Floor k X.length T)
    (_hk : 11 ≤ k) (a : X.length = (k+1)/2) (big : k < Y.length) (hx : x ∈ X) (hy : y ∈ Y)
    (q : k = entries T Y y + X.length) (c : Bad k (flip T x y) U V)
    (hu : y ∈ U) (hv : x ∈ V) (small : min U.length V.length ≤ X.length) :
    ∀ i ∈ X, i ∉ U := by
  intro i ix iu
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
  have pos := List.length_pos_of_mem ((ma i).mpr ⟨ix,iu⟩)
  have first : A.length + Y.length + V.length + k ≤ n + B.length := by
    apply overlap (U := U) b f c.ny
    · change 0 < A.length ∧ A.length < X.length
      omega
    intro i ix iu j jv
    exact ((c.cross i iu j jv).resolve_left (fun e => yx (e.1 ▸ ix))).1
  by_cases short : B.length < X.length
  · have second : B.length + X.length + U.length + k ≤ n + A.length := by
      apply overlap (U := V) b.dual f.dual c.nx
      · change 0 < B.length ∧ B.length < X.length
        omega
      intro i iy iv j ju
      exact ((c.cross j ju i iv).resolve_left (fun e => xy (e.2 ▸ iy))).1
    omega
  omega

/-- All but one member of X and the predecessors of y in Y exhaust the
new separator. Thus every old outneighbor of y in Y is in V, and every
old separator vertex beating y is in U. -/
private theorem general_overlap (t : Tournament T) (b : Bad k T X Y) (f : Floor k X.length T)
    (hk : 11 ≤ k) (a : X.length = (k+1)/2) (big : k < Y.length) (hx : x ∈ X) (hy : y ∈ Y)
    (q : entries T Y y + X.length = k) (c : Bad k (flip T x y) U V)
    (hu : y ∈ U) (hv : x ∈ V) (small : min U.length V.length ≤ X.length) :
    (∀ i ∈ Y, T y i → i ∈ V) ∧ (∀ i, i ∉ X → i ∉ Y → T i y → i ∈ U) := by
  have outside := general_no_intersection t b f hk a big hx hy q.symm c hu hv small
  let P := X.erase x
  let Q := Y.filter fun v => decide (T v y)
  have mp (i) : i ∈ P ↔ i ≠ x ∧ i ∈ X := b.nx.mem_erase_iff
  have mq (i) : i ∈ Q ↔ i ∈ Y ∧ T i y := by simp [Q]
  have np : P.Nodup := b.nx.erase x
  have nq : Q.Nodup := b.ny.filter _
  have both : (P ++ Q).Nodup := List.nodup_append.mpr
    ⟨np,nq,fun i hi j hj eq =>
      b.disjoint t i ((mp i).mp hi).2 (eq.symm ▸ ((mq j).mp hj).1)⟩
  have noU (i) (iy : i ∈ Y) (ne : i ≠ y) : i ∉ U := by
    intro iu
    exact t.2 x i (b.cross x hx i iy) ((c.cross i iu x hv).resolve_left (fun h => ne h.1)).1
  have ft := (flip_spec (D := fun _ _ => True) t (fun _ _ _ => trivial)
    (x := x) (y := y) ⟨b.cross x hx y hy,trivial⟩).1
  have nd : ((P ++ Q) ++ (U ++ V)).Nodup := by
    refine List.nodup_append.mpr ⟨both,c.nd ft,?_⟩
    intro i hi j hj eq
    subst j
    have dis : i ∉ U ∧ i ≠ x ∧ T i y := by
      rcases List.mem_append.mp hi with pi|qi
      · obtain ⟨ne,ix⟩ := (mp i).mp pi
        exact ⟨outside i ix,ne,b.cross i ix y hy⟩
      · obtain ⟨iy,iy'⟩ := (mq i).mp qi
        exact ⟨noU i iy (fun e => t.1.1 y (e ▸ iy')),
          fun e => b.disjoint t x hx (e ▸ iy),iy'⟩
    have iv := (List.mem_append.mp hj).resolve_left dis.1
    exact t.2 i y dis.2.2 ((c.cross y hu i iv).resolve_left (fun e => dis.2.1 e.2)).1
  have live (i) (ip : i ∉ P) (iq : i ∉ Q) : i ∈ U ∨ i ∈ V := by
    apply Classical.byContradiction
    intro no
    have fresh : i ∉ (P ++ Q) ++ (U ++ V) := by simp only [List.mem_append,ip,iq,no]; simp
    have all := List.nodup_cons.mpr ⟨fresh,nd⟩
    have count := all.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
    have lp : P.length = X.length - 1 := List.length_erase_of_mem hx
    change Q.length + X.length = k at q
    simp only [List.length_cons,List.length_append,List.length_finRange] at count
    have := c.size
    omega
  constructor
  · intro i iy yi
    have ix : i ∉ X := fun e => b.disjoint t i e iy
    exact (live i (fun e => ix ((mp i).mp e).2) (fun e => t.2 y i yi ((mq i).mp e).2)).resolve_left
      (noU i iy (fun e => t.1.1 y (e ▸ yi)))
  · intro i ix iy iy'
    apply (live i (fun e => ix ((mp i).mp e).2) (fun e => iy ((mq i).mp e).1)).resolve_right
    intro iv
    exact t.2 i y iy' ((c.cross y hu i iv).resolve_left (fun e => ix (e.2.symm ▸ hx))).1

/-- A vertex on a small source side has too few predecessors to be
the far endpoint of the reversed path. -/
private theorem general_degree {a : Nat} (t : Tournament T) (b : Bad k T U V)
    (hu : U.length ≤ a) (i) (hi : i ∈ U) : indeg T i ≤ k + a - 2 := by
  have bound : V.length ≤ indeg (rev T) i := by
    rw [indeg_eq_filter]
    apply b.ny.length_le_of_subset
    intro j hj
    exact List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true (b.cross i hi j hj)⟩
  have := indeg_add_rev t i
  have := b.size
  have := i.isLt
  omega

/-- Reverse x → y → z. A small obstruction cannot cross the second
reversal because of the degrees. To cross only the first it must place
z in the sink, which is impossible after reversing y → z. -/
private theorem general_double (t : Tournament T) (sub : Subgraph T D)
    (b : Bad k T X Y) (f : Floor k X.length T) (hk : 11 ≤ k) (a : X.length = (k+1)/2) (big : k < Y.length)
    (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Y) (q : entries T Y y + X.length = k)
    (e : D y x) (arc : T y z) (back : D z y) (dy : indeg T y + k + X.length ≤ n)
    (dz : k+X.length ≤ indeg T z) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ X.length → Bad k T P Q := by
  have xy := b.cross x hx y hy
  have ne : x ≠ y := fun eq => t.1.1 y (eq ▸ xy)
  have yz : y ≠ z := fun eq => t.1.1 z (eq ▸ arc)
  have zx : z ≠ x := fun eq => b.disjoint t x hx (eq ▸ hz)
  obtain ⟨t₁,s₁,tr₁,_⟩ := flip_spec t sub (x := x) (y := y) ⟨xy,e⟩
  have flex : Flex (flip T x y) D y z := ⟨.inr ⟨arc,fun h => ne h.1.symm⟩,back⟩
  obtain ⟨t₂,s₂,tr₂,_⟩ := flip_spec t₁ s₁ flex
  have balance := tr₁.trans_endpoint tr₂ (Ne.symm zx)
  have final := indeg_add_rev t₂ y
  have degz := balance.2.2.1
  have degy := balance.2.2.2 y (Ne.symm ne) yz
  have yx : flip (flip T x y) y z y x := .inr ⟨.inl ⟨rfl,rfl⟩,fun h => zx h.2.symm⟩
  refine ⟨_,t₂,s₂,fun c => t₂.2 x y (c.cross x hx y hy) yx,?_⟩
  intro U V c small
  have no : ¬ (z ∈ U ∧ y ∈ V) := by
    rintro ⟨zu,yv⟩
    by_cases us : U.length ≤ X.length
    · have := general_degree t₂ c us z zu
      omega
    · have := general_degree (rev_tournament t₂) c.dual (a := X.length) (by omega) y yv
      omega
  have old : Bad k (flip T x y) U V := by
    refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
    intro i iu j jv
    exact ((c.cross i iu j jv).resolve_left (fun eq => no ⟨eq.1 ▸ iu,eq.2 ▸ jv⟩)).1
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro i iu j jv
  rcases old.cross i iu j jv with ⟨rfl,rfl⟩|h
  · have zv := (general_overlap t b f hk a big hx hy q old iu jv small).1 z hz arc
    exact False.elim (t₂.2 _ _ (c.cross _ iu z zv) (.inl ⟨rfl,rfl⟩))
  exact h.1

variable {F H : List (Fin n)}

/-- At least half the heads attain the maximum internal score. -/
private theorem general_heads (hk : 11 ≤ k) (t : Tournament T) (nf : F.Nodup) (fy : F ⊆ Y) (many : k ≤ F.length)
    (low : ∀ y ∈ F, entries T Y y ≤ k/2) :
    F.length ≤ k+1 ∧ ∃ G : List (Fin n), G.Nodup ∧ G ⊆ F ∧ F.length ≤ 2 * G.length ∧
      ∀ y ∈ G, entries T Y y = k/2 ∧ ∀ z ∈ Y, T z y → z ∈ F := by
  have cap (y) (hy : y ∈ F) := Nat.le_trans (entries_le T nf fy y) (low y hy)
  have upper : F.length ≤ k+1 := by have := (score_limit t nf cap).1; omega
  let G := F.filter fun y => decide (entries T F y = k/2)
  have mark (y) : y ∈ G ↔ y ∈ F ∧ entries T F y = k/2 := by simp [G]
  have bound (R : List (Fin n)) (sub : R ⊆ F) :
      (R.map (entries T F)).sum ≤ (k/2-1) * R.length +
        (R.filter fun y => decide (entries T F y = k/2)).length := by
    induction R with
    | nil => simp
    | cons y r ih =>
      have := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have := cap y (sub (by simp))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      by_cases eq : entries T F y = k/2 <;> simp only [List.filter_cons, eq, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, List.length_cons] <;> omega
  refine ⟨upper,G,nf.filter _,fun _ h => (List.mem_filter.mp h).1,?_,?_⟩
  · have total := internal_count t nf
    have count : (F.map (entries T F)).sum ≤ (k/2-1)*F.length + G.length := bound F (fun _ h => h)
    have mul := Nat.mul_le_mul_right F.length (show 2*(k/2-1)+2 ≤ F.length by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at mul
    omega
  intro y hy
  obtain ⟨yf,full⟩ := (mark y).mp hy
  have := entries_le T nf fy y
  have := low y yf
  refine ⟨by omega,?_⟩
  intro z zy e
  apply Classical.byContradiction
  intro no
  have fresh : z ∉ F.filter (fun i => decide (T i y)) := fun h => no (List.mem_filter.mp h).1
  have dist := List.nodup_cons.mpr ⟨fresh,nf.filter _⟩
  have incl : z :: (F.filter fun i => decide (T i y)) ⊆ Y.filter (fun i => decide (T i y)) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|p
    · exact List.mem_filter.mpr ⟨zy,decide_eq_true e⟩
    obtain ⟨fi,iy⟩ := List.mem_filter.mp p
    exact List.mem_filter.mpr ⟨fy fi,iy⟩
  have gain : entries T F y + 1 ≤ entries T Y y := dist.length_le_of_subset incl
  omega

/-- Count all arcs on F and H together. F cannot absorb enough losses
for every vertex of H to have fewer than k losses in Y. -/
private theorem general_exit (hk : 11 ≤ k) (t : Tournament T) (b : Bad k T X Y)
    (nd : (F ++ H).Nodup) (inY : F ++ H ⊆ Y) (many : k ≤ F.length) (lh : 4 ≤ H.length) (more : F.length < 4 * H.length)
    (low : ∀ y ∈ F, entries T Y y ≤ k/2) : ∃ z ∈ H, k + X.length ≤ indeg T z := by
  apply Classical.byContradiction
  intro no
  have limit (z) (hz : z ∈ H) : entries T Y z ≤ k-1 := by
    have zy := inY (List.mem_append.mpr (.inr hz))
    let Q := Y.filter fun i => decide (T i z)
    have dis : (X ++ Q).Nodup := by
      refine List.nodup_append.mpr ⟨b.nx,b.ny.filter _,?_⟩
      intro i hi j hj eq
      exact b.disjoint t j (eq ▸ hi) (List.mem_filter.mp hj).1
    have incl : X ++ Q ⊆ (List.finRange n).filter fun i => decide (T i z) := by
      intro i hi
      refine List.mem_filter.mpr ⟨List.mem_finRange i,?_⟩
      rcases List.mem_append.mp hi with ix|iq
      · exact decide_eq_true (b.cross i ix z zy)
      exact (List.mem_filter.mp iq).2
    have count := dis.length_le_of_subset incl
    rw [List.length_append,← indeg_eq_filter] at count
    change Q.length ≤ k-1
    have lt := Nat.lt_of_not_le (fun le => no ⟨z,hz,le⟩)
    omega
  have sum (R : List (Fin n)) (g : Nat) (cap : ∀ v ∈ R, entries T Y v ≤ g) :
      (R.map (entries T (F ++ H))).sum ≤ g * R.length := by
    induction R with
    | nil => simp
    | cons i r ih =>
      have := Nat.le_trans (entries_le T nd inY i) (cap i (by simp))
      have := ih (fun v hv => cap v (List.mem_cons_of_mem _ hv))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have := sum F (k/2) low
  have := sum H (k-1) limit
  have count := internal_count t nd
  rw [List.length_append,List.map_append,List.sum_append] at count
  rw [Nat.add_mul,Nat.mul_add F.length,Nat.mul_add H.length,Nat.mul_comm H.length F.length] at count
  have ff := Nat.mul_le_mul_right F.length (show 2*(k/2) ≤ F.length by omega)
  rw [Nat.mul_assoc] at ff
  have fh := Nat.mul_le_mul_right H.length many
  have hh := Nat.mul_le_mul_right H.length lh
  have kh := Nat.mul_le_mul_right H.length (show k-1+1 ≤ k by omega)
  rw [Nat.add_mul,Nat.one_mul] at kh
  omega

/-- A failed single flip bounds the indegree of its head. At these orders
the bound suffices for every head at the threshold. Count the
arcs on all flexible heads and their candidate exits to find a second
endpoint whose indegree remains high after reversing the path. -/
theorem general_centre {n k : Nat} {D T : Digraph n} {X Y : List (Fin n)}
    (hk : 11 ≤ k) (hn : 3*k+1 ≤ n)
    (t : Tournament T) (sub : Subgraph T D) (h : Strong D (2*k-1))
    (f : Floor k X.length T) (b : Bad k T X Y) (a : X.length = (k+1)/2) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ X.length → Bad k T P Q := by
  apply Classical.byContradiction
  intro stuck
  have big := b.size
  have newCut (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (e : D y x) :
      ∃ U V, Bad k (flip T x y) U V ∧ min U.length V.length ≤ X.length ∧ y ∈ U ∧ x ∈ V := by
    obtain ⟨ft,fs,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y hy,e⟩
    apply Classical.byContradiction
    intro no
    apply stuck
    refine ⟨_,ft,fs,fun c => ft.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),?_⟩
    intro U V c small
    refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
    intro i hi j hj
    exact ((c.cross i hi j hj).resolve_left (fun eq =>
      no ⟨U,V,c,small,eq.1 ▸ hi,eq.2 ▸ hj⟩)).1
  obtain ⟨F,Z,nf,nz,split,mf,mz⟩ := split_vertices Y (fun y => ∃ x ∈ X, D y x) b.ny
  have fy : F ⊆ Y := fun y hy => ((mf y).mp hy).1
  have zy : Z ⊆ Y := fun z hz => ((mz z).mp hz).1
  have fz (y) (hy : y ∈ F) : y ∉ Z := fun hz => ((mz y).mp hz).2 ((mf y).mp hy).2
  have many : k ≤ F.length := by
    obtain ⟨H,nh,len,hit⟩ := available (k := k) t h b b.nx (fun _ h => h) b.lx
    have le := nh.length_le_of_subset (l₂ := F) (fun i hi => (mf i).mpr (hit i hi))
    omega
  have low (y) (hy : y ∈ F) : entries T Y y ≤ k/2 := by
    obtain ⟨yy,x,hx,e⟩ := (mf y).mp hy
    obtain ⟨U,V,c,small,yu,xv⟩ := newCut x hx y yy e
    apply Nat.le_of_not_gt
    intro high
    have old := safe_flip t b f hx yy (by omega) (by omega)
      (.inl (by omega)) c (by omega)
    exact t.2 x y (b.cross x hx y yy) (old.cross y yu x xv)
  obtain ⟨upper,G,ng,gf,lg,reg⟩ := general_heads hk t nf fy many low
  obtain ⟨H,W,nh,nw,part,mh,mw⟩ := split_vertices Z (fun z => ∃ y ∈ G, D z y) nz
  have hz : H ⊆ Z := fun z zh => ((mh z).mp zh).1
  have wz : W ⊆ Z := fun z zw => ((mw z).mp zw).1
  have xg : (X ++ G).Nodup := List.nodup_append.mpr
    ⟨b.nx,ng,fun i ix j jg eq => b.disjoint t j (eq ▸ ix) (fy (gf jg))⟩
  have dis (i) (hi : i ∈ X ++ G) : i ∉ W := by
    rcases List.mem_append.mp hi with ix|ig
    · exact fun iw => b.disjoint t i ix (zy (wz iw))
    exact fun iw => fz i (gf ig) (wz iw)
  have lh : 4 ≤ H.length ∧ F.length < 4 * H.length := by
    by_cases pos : 0 < W.length
    · have nd : ((X ++ G) ++ W).Nodup := List.nodup_append.mpr
        ⟨xg,nw,fun i hi j hj eq => dis i hi (eq.symm ▸ hj)⟩
      have bound := separated (k := k) h nd (by rw [List.length_append]; omega) pos dis (by
        intro z zw i hi e
        rcases List.mem_append.mp hi with ix|ig
        · exact ((mz z).mp (wz zw)).2 ⟨i,ix,e⟩
        exact ((mw z).mp zw).2 ⟨i,ig,e⟩)
      rw [List.length_append] at bound
      have := b.size
      omega
    omega
  have fh : (F ++ H).Nodup := List.nodup_append.mpr
    ⟨nf,nh,fun i hi j hj eq => fz i hi (eq.symm ▸ hz hj)⟩
  have incl : F ++ H ⊆ Y := fun _ hi => (List.mem_append.mp hi).elim (fun h => fy h) (fun h => zy (hz h))
  obtain ⟨z,zh,dz⟩ := general_exit hk t b fh incl many lh.1 lh.2 low
  obtain ⟨zz,y,yg,back⟩ := (mh z).mp zh
  obtain ⟨yy,x,hx,e⟩ := (mf y).mp (gf yg)
  have yz : T y z := by
    have ne : y ≠ z := fun eq => fz y (gf yg) (eq.symm ▸ zz)
    exact (t.1.2 y z ne).resolve_right fun e => fz z ((reg y yg).2 z (zy zz) e) zz
  obtain ⟨U,V,c,small,yu,xv⟩ := newCut x hx y yy e
  have us : U.length ≤ X.length := by
    let B := Y.filter fun i => decide (i ∈ V)
    have le : B.length ≤ V.length := List.Nodup.length_le_of_subset (b.ny.filter _)
      (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
    have bound : Y.length + entries (rev T) X x ≤ B.length + k :=
      (survive t b hx yy c yu xv).2.2
    omega
  obtain ⟨ft,_,tr,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y yy,e⟩
  have dy := general_degree ft c us y yu
  have loss := tr.2.2.1
  exact stuck (general_double t sub b f hk a (by omega) hx yy (zy zz)
    (by rw [(reg y yg).1]; omega) e yz back (by omega) dz)

/-- Raise the central floor once, then continue by single flips. -/
theorem finish_centre {n k : Nat} {D T : Digraph n} (hk : 11 ≤ k) (hn : 3*k+1 ≤ n)
    (h : Strong D (2*k-1)) (t : Tournament T) (sub : Subgraph T D)
    (f : Floor k ((k+1)/2) T) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Strong V k := by
  suffices ∃ U : Digraph n, Tournament U ∧ Subgraph U D ∧ Floor k ((k+1)/2+1) U by
    obtain ⟨U,tu,su,fu⟩ := this
    exact finish_floor h (by omega) (by omega) tu su fu (by omega)
  apply raise_floor t sub f
  intro U X Y tu su fu b eq
  by_cases xy : X.length ≤ Y.length
  · rw [Nat.min_eq_left xy] at eq
    rw [← eq] at fu ⊢
    exact general_centre hk hn tu su h fu b eq
  rw [Nat.min_eq_right (by omega)] at eq
  rw [← eq] at fu ⊢
  obtain ⟨V,tv,sv,gone,safe⟩ := general_centre hk hn (rev_tournament tu) (rev_subgraph su)
    (rev_strong h) fu.dual b.dual eq
  refine ⟨rev V,rev_tournament tv,rev_subgraph sv,fun c => gone c.dual,?_⟩
  intro A B c bound
  exact (safe B A c.dual (by rwa [Nat.min_comm])).dual

end Spanning
