module

public import Spanning.EightSideOverlap
public import Spanning.EightSideSeparator
public import Spanning.SevenSide

@[expose] public section
namespace Spanning.EightSide
open Classical
variable {n : Nat} {T D W : Digraph n} {X Y U V : List (Fin n)} {x y z : Fin n}

private theorem upper (t : Tournament T) (c : Bad 17 T U V) (small : U.length ≤ 8)
    (i) (hi : i ∈ U) : indeg T i ≤ 23 := by
  have := six_wins_bound t c.nx c.ny (c.disjoint t) i (c.cross i hi)
  have := c.size
  omega

private theorem degree (hn : 52 ≤ n) (t : Tournament T) (f : Floor 17 8 T) :
    ∀ i, 17 ≤ indeg T i := by
  apply SevenSide.degree t (by omega)
  intro P Q c
  have := f P Q c
  omega

private theorem preserve (hn : 52 ≤ n) (t : Tournament T)
    (f : Floor 17 8 T) (tr : Transfer T W x z) (dz : 17 < indeg T z) :
    ∀ i, 17 ≤ indeg W i := by
  intro i
  have := degree hn t f i
  by_cases ix : i = x
  · subst i
    have := tr.2.1
    omega
  by_cases iz : i = z
  · subst i
    have := tr.2.2.1
    omega
  rwa [tr.2.2.2 i ix iz]

private theorem short (hn : 52 ≤ n) (tw : Tournament W)
    (c : Bad 17 W U V) (small : min U.length V.length ≤ 8)
    (i) (iv : i ∈ V) (deg : indeg W i ≤ 24) : U.length ≤ 8 := by
  by_cases le : V.length ≤ 8
  · have := upper (rev_tournament tw) c.dual le i iv
    have := indeg_add_rev tw i
    omega
  omega

private theorem single (hn : 52 ≤ n)
    (t : Tournament T) (sub : Subgraph T D) (f : Floor 17 8 T)
    (b : Bad 17 T X Y) (eq : X.length = 8) (fail : ¬ Improves T D X Y)
    (hx : x ∈ X) (hy : y ∈ Y) (e : D y x) :
    indeg T y ≤ 24 ∧ entries T Y y ≤ 9 ∧
    (¬ Exceptional T X Y x → entries T Y y = 9 → indeg T y = 17) := by
  obtain ⟨tw,sw,tr,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y hy,e⟩
  obtain ⟨U,V,c,small,yu,xv⟩ :
      ∃ U V, Bad 17 (flip T x y) U V ∧ min U.length V.length ≤ 8 ∧ y ∈ U ∧ x ∈ V := by
    apply Classical.byContradiction
    intro no
    apply fail
    refine ⟨_,tw,sw,fun c => tw.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),?_⟩
    intro P Q c small
    refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
    intro i hi j hj
    exact ((c.cross i hi j hj).resolve_left (fun eq =>
      no ⟨P,Q,c,small,eq.1 ▸ hi,eq.2 ▸ hj⟩)).1
  have dx := upper t b (by omega) x hx
  have us := short hn tw c small x xv (by rw [tr.2.1]; omega)
  have dy := upper tw c us y yu
  have loss := tr.2.2.1
  refine ⟨by omega,?_,?_⟩
  · apply Nat.le_of_not_gt
    intro too
    have dis := outside t b f eq hx hy (by omega) c yu xv us
    have none : X.filter (fun i => decide (i ∈ U)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      simp [dis i hi]
    have bound := (survive t b hx hy c yu xv).1
    rw [none,List.length_nil] at bound
    omega
  intro ok q
  have one := first t b f eq hx hy (by omega) c yu xv us (.inl (by omega)) ok
  have := degree hn t f y
  have := six_wins_bound tw c.nx c.ny (c.disjoint tw) y (c.cross y yu)
  have := c.size
  omega

private theorem double (hn : 52 ≤ n)
    (t : Tournament T) (sub : Subgraph T D) (f : Floor 17 8 T)
    (b : Bad 17 T X Y) (eq : X.length = 8) (fail : ¬ Improves T D X Y)
    (hx : x ∈ X) (ok : ¬ Exceptional T X Y x) (hy : y ∈ Y)
    (e : D y x) (q : 8 ≤ entries T Y y)
    (zx : z ∉ X)
    (target : (z ∈ Y ∧ 25 ≤ indeg T z) ∨ (entries T Y y = 9 ∧ z ∉ Y ∧
      17 + entries T X z < indeg T z ∧ 8 ≤ entries T Y z)) : ¬ Flex T D y z := by
  intro yz
  have yx : y ≠ x := fun eq => b.disjoint t x hx (eq ▸ hy)
  have xz : x ≠ z := fun e => zx (e ▸ hx)
  have yn : y ≠ z := fun e => t.1.1 z (e ▸ yz.1)
  obtain ⟨t1,s1,tr1,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y hy,e⟩
  have next : Flex (flip T x y) D y z := ⟨.inr ⟨yz.1,fun e => yx e.1⟩,yz.2⟩
  obtain ⟨tw,sw,tr2,_⟩ := flip_spec t1 s1 next
  have tr := tr1.trans_endpoint tr2 xz
  have dx := upper t b (by omega) x hx
  have singleBound := single hn t sub f b eq fail hx hy e
  have dy := singleBound.1
  have dw := preserve hn t f tr (by rcases target with h|h <;> omega)
  apply fail
  refine ⟨_,tw,sw,fun c => tw.2 x y (c.cross x hx y hy)
    (.inr ⟨.inl ⟨rfl,rfl⟩,fun e => xz e.2⟩),?_⟩
  intro U V c small
  have old : Bad 17 (flip T x y) U V := by
    refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
    intro i iu j jv
    rcases c.cross i iu j jv with ⟨rfl,rfl⟩|a
    · have us := short hn tw c small _ jv (by rw [tr.2.2.2 _ yx yn]; omega)
      exfalso
      rcases target with high|⟨q',zy,out,many⟩
      · have := upper tw c us _ iu
        have := tr.2.2.1
        omega
      exact separator t b f eq hx hy (singleBound.2.2 ok q') (by omega) zx zy out many tw c iu jv (SevenSide.lower tw dw c) us
    exact a.1
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro i iu j jv
  rcases old.cross i iu j jv with ⟨rfl,rfl⟩|a
  · have us := short hn tw c small _ jv (by rw [tr.2.1]; omega)
    exfalso
    have extra : 9 ≤ entries T Y i ∨ ∃ z ∈ Y, T i z ∧ z ∉ V := by
      rcases target with ⟨zy,_⟩|⟨q',_⟩
      · exact .inr ⟨z,zy,yz.1,fun zv => tw.2 _ _ (c.cross _ iu z zv) (.inl ⟨rfl,rfl⟩)⟩
      exact .inl (by omega)
    have one := first t b f eq hx hy q old iu jv us extra ok
    have := SevenSide.lower tw dw c
    omega
  exact a.1

theorem reduce (hn : 52 ≤ n)
    (t : Tournament T) (sub : Subgraph T D) (f : Floor 17 8 T)
    (b : Bad 17 T X Y) (eq : X.length = 8) (fail : ¬ Improves T D X Y) :
    Stuck T D X Y := by
  have one := fun {x y} => single (x := x) (y := y) hn t sub f b eq fail
  have two := fun {x y z} => double (x := x) (y := y) (z := z) hn t sub f b eq fail
  constructor
  · intro x hx y hy e
    exact (one hx hy e).2.1
  · intro x hx ok y hy e q z hz dz
    exact two hx ok hy e q (fun a => b.disjoint t z a hz) (.inl ⟨hz,dz⟩)
  · intro x hx ok y hy e q
    exact (one hx hy e).2.2 ok q
  intro x hx ok y hy e q z zx zy out many
  exact two hx ok hy e (by omega) zx (.inr ⟨q,zy,out,many⟩)

end Spanning.EightSide
