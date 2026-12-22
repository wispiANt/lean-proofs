module

public import EH26.SpliceDecode

/-! The common tangent yields a boundary with the specified extreme points.
Its two discarded pieces pass the tests used by the decoder. -/

@[expose] public section
namespace EH26.Splice
open EH26.Geo Erdos838.Geometry EH25.Geo.Cutting
open EH26.Alt (val between)

variable {xs a b A B S T L R : List Point} {d : Dir} {u v : Point}

theorem slant_eq_val (d : Dir) (u v : Point) : slant d u v = val d u v := by
  cases d <;> simp only [slant,height,slope,val,Rat.div_def] <;> grind

private theorem first_extreme (o : Ordered xs) (n : xs ≠ []) :
    First xs (first xs) := by
  cases xs with
  | nil => contradiction
  | cons y ys =>
    refine ⟨List.mem_cons_self,?_⟩
    intro x hx ne
    exact (List.pairwise_cons.mp o).1 x ((List.mem_cons.mp hx).resolve_left ne)

private theorem last_extreme (o : Ordered xs) (n : xs ≠ []) :
    Last xs (last xs) := by
  refine ⟨last_rule xs n,?_⟩
  have rev : EH26.Alt.Decreasing xs.reverse := List.pairwise_reverse.mpr o
  intro x hx ne
  have m : x ∈ xs.reverse := List.mem_reverse.mpr hx
  unfold last at ne ⊢
  generalize xs.reverse = ys at m ne rev ⊢
  cases ys with
  | nil => contradiction
  | cons y ys =>
    exact (List.pairwise_cons.mp rev).1 x ((List.mem_cons.mp m).resolve_left ne)

private theorem first_append (L R : List Point) (h : L ≠ []) :
    first (L++R) = first L := by cases L <;> simp_all [first]

private theorem last_append (L R : List Point) (h : R ≠ []) :
    last (L++R) = last R := by
  unfold last
  rw [List.reverse_append,first_append _ _ (by simpa using h)]

private theorem retain (l : (A++u::S).Sublist a) (r : (T++v::B).Sublist b)
    (o : Ordered (a++b)) (homL : Homogeneous (A++u::S) d)
    (homR : Homogeneous (T++v::B) d) (t : Tangent d (A++u::S) (T++v::B) u v) :
    Homogeneous ((A++[u])++(v::B)) d := by
  have sep := (List.pairwise_append.mp o).2.2
  have uv := sep u (l.subset (by simp)) v (r.subset (by simp))
  have left : Ordered (A++u::S) := List.Pairwise.sublist l (List.pairwise_append.mp o).1
  have right : Ordered (T++v::B) := List.Pairwise.sublist r (List.pairwise_append.mp o).2.1
  have au (x) (hx : x ∈ A) := (List.pairwise_append.mp left).2.2 x hx u (by simp)
  have vb := (List.pairwise_cons.mp (List.pairwise_append.mp right).2.1).1
  have slopeR (y) (hy : y ∈ B) : val d u v < val d v y := by
    simpa only [slant_eq_val] using t.keepRight y (by simp [hy]) (vb _ hy)
  have edge : Homogeneous ([u]++v::B) d := by
    refine glue ?_ (hom_sub homR (List.sublist_append_right ..).subset) ?_ vb ?_
    · intro x hx y hy z hz xy yz
      simp at hx hy hz
      grind
    · simpa using uv
    · simpa using slopeR
  rw [List.append_assoc,List.singleton_append]
  refine glue (hom_sub homL ?_) edge au (fun y hy => sep _ (l.subset (by simp))
    _ (r.subset (List.mem_append.mpr (.inr hy)))) ?_
  · exact ((List.Sublist.cons_cons u (List.nil_sublist S)).append_left A).subset
  · intro x hx y hy
    have slopeL : val d x u < val d u v := by
      simpa only [slant_eq_val] using t.keepLeft x (by simp [hx]) (au _ hx)
    rcases List.mem_cons.mp hy with rfl|hy
    · exact slopeL
    have := (between uv (vb y hy) (slopeR y hy)).1
    grind only

private theorem lost_left (h : Valid xs) (l : (A++u::S).Sublist xs)
    (hom : Homogeneous (A++u::S) d) (t : Tangent d (A++u::S) R u v) :
    S ∈ tails xs d u (val d u v) := by
  have s := (List.sublist_append_right A (u::S)).trans l
  have ord := (h.sub s).order
  refine tail_mem.mpr ⟨(List.tail_sublist (u::S)).trans s,
    hom_sub hom (List.sublist_append_right ..).subset,?_⟩
  intro x hx
  have ux := (List.pairwise_cons.mp ord).1 x hx
  exact ⟨ux,by simpa only [slant_eq_val] using t.loseLeft x (by simp [hx]) ux⟩

private theorem lost_right (h : Valid xs) (r : (T++v::B).Sublist xs)
    (hom : Homogeneous (T++v::B) d) (t : Tangent d L (T++v::B) u v) :
    v::T.reverse ∈ ends xs d v (val d u v) := by
  have s := (List.Sublist.cons_cons v (List.nil_sublist B)).append_left T
  refine (end_mem h).mpr ⟨by simpa using (s.trans r).reverse, by simp,
    hom_sub hom ?_, T.reverse, rfl, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · simp
    exact List.mem_append.mpr (.inl (List.mem_reverse.mp hx))
  · intro y hy
    have m := List.mem_reverse.mp hy
    have yv := (List.pairwise_append.mp (h.sub r).order).2.2 y m v (by simp)
    exact Rat.le_of_lt (by simpa only [slant_eq_val] using t.loseRight y (by simp [m]) yv)

/-- Splice the rooted input pair in one direction, retaining enough data to
locate it in the decoder list. -/
theorem join_pair (h : Valid xs) (ab : (a++b).Sublist xs)
    (le : L ∈ chains a d) (ri : R ∈ chains b d) :
    ∃ c, c.Sublist xs ∧ Boundary d (first L) (last R) c ∧ (L,R) ∈ decode xs a b d c := by
  obtain ⟨l,nL,homL⟩ := mem_chains.mp le
  obtain ⟨r,nR,homR⟩ := mem_chains.mp ri
  have left := l.trans ((List.sublist_append_left a b).trans ab)
  have right := r.trans ((List.sublist_append_right a b).trans ab)
  have o := (h.sub ab).order
  have sep := (List.pairwise_append.mp o).2.2
  obtain ⟨u,v,t⟩ := tangent h left.subset right.subset nL nR
    (fun x hx y hy => sep _ (l.subset hx) _ (r.subset hy)) d
  obtain ⟨A,S,rfl⟩ := List.mem_iff_append.mp t.left
  obtain ⟨T,B,rfl⟩ := List.mem_iff_append.mp t.right
  have lp := ((List.Sublist.cons_cons u (List.nil_sublist S)).append_left A).trans l
  have rs := (List.sublist_append_right T (v::B)).trans r
  have sub := (lp.append rs).trans ab
  have ord := (h.sub sub).order
  have head : first ((A++[u])++(v::B)) = first (A++u::S) := by
    cases A <;> simp [first]
  have foot : last ((A++[u])++(v::B)) = last (T++v::B) := by
    rw [last_append _ _ (by simp),last_append T _ (by simp)]
  refine ⟨_,sub,⟨ord,?_,?_,retain l r o homL homR t⟩,decode_mem o lp.subset rs.subset
    (lost_left h left homL t) (lost_right h right homR t)⟩
  · rw [← head]
    exact first_extreme ord (by simp)
  · rw [← foot]
    exact last_extreme ord (by simp)

end EH26.Splice
