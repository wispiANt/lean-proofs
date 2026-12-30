module

public import Spanning.SevenSideCross
public import Spanning.SevenSideSeparator

@[expose] public section
namespace Spanning.SevenSide
open Classical
variable {n k : Nat} {T D W : Digraph n} {X Y U V : List (Fin n)} {x y z : Fin n}

private theorem preserve (hk : 15 ≤ k) (hn : 3*k+1 ≤ n) (t : Tournament T)
    (f : Floor k 7 T) (tw : Tournament W) (tr : Transfer T W x z)
    (dx : indeg T x ≤ k+5) (dz : k < indeg T z) :
    (∀ i, k ≤ indeg W i) ∧ Floor k 3 W := by
  have sem (i) : k ≤ indeg W i ∧ k ≤ indeg (rev W) i := by
    have := degree t (by omega) f i
    have := degree (rev_tournament t) (by omega) f.dual i
    have := indeg_add_rev t i
    have := indeg_add_rev tw i
    by_cases ix : i = x
    · subst i
      have := tr.2.1
      omega
    by_cases iz : i = z
    · subst i
      have := tr.2.2.1
      omega
    have := tr.2.2.2 i ix iz
    omega
  exact ⟨fun i => (sem i).1,floor_of_degree (l := 0) tw sem⟩

private theorem short (hk : 15 ≤ k) (hn : 3*k+1 ≤ n) (tw : Tournament W)
    (c : Bad k W U V) (small : min U.length V.length ≤ 7)
    (i) (iv : i ∈ V) (deg : indeg W i ≤ k+6) : U.length ≤ 7 := by
  by_cases le : V.length ≤ 7
  · have := upper (rev_tournament tw) c.dual le i iv
    have := indeg_add_rev tw i
    omega
  omega

private theorem single (hk : 15 ≤ k) (hn : 3*k+1 ≤ n)
    (t : Tournament T) (sub : Subgraph T D) (f : Floor k 7 T)
    (b : Bad k T X Y) (eq : X.length = 7) (fail : ¬ Improves k T D X Y)
    (hx : x ∈ X) (hy : y ∈ Y) (e : D y x) :
    indeg T y ≤ k+6 ∧ entries T Y y ≤ k-7 ∧
    (¬ Excluded k T X Y x → 4 ≤ entries T Y y → indeg T y = k) := by
  obtain ⟨tw,sw,tr,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y hy,e⟩
  obtain ⟨U,V,c,small,yu,xv⟩ :
      ∃ U V, Bad k (flip T x y) U V ∧ min U.length V.length ≤ 7 ∧ y ∈ U ∧ x ∈ V := by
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
  have us := short hk hn tw c small x xv (by rw [tr.2.1]; omega)
  have dy := upper tw c us y yu
  have deg := degree t (by omega) f
  obtain ⟨le,bad⟩ := first (W := flip T x y) hk t deg b f eq hx hy c yu xv us
  have loss := tr.2.2.1
  refine ⟨by omega,le,?_⟩
  intro ok q
  apply Classical.byContradiction
  intro ne
  have := deg y
  obtain ⟨dw,fw⟩ := preserve hk hn t f tw tr dx (by omega)
  apply ok (bad q tw dw fw c ?_)
  intro i ix j _ ij
  exact (ij.resolve_left (fun e => b.disjoint t y (e.1 ▸ ix) hy)).1

private theorem double (hk : 15 ≤ k) (hn : 3*k+1 ≤ n)
    (t : Tournament T) (sub : Subgraph T D) (f : Floor k 7 T)
    (b : Bad k T X Y) (eq : X.length = 7) (fail : ¬ Improves k T D X Y)
    (hx : x ∈ X) (ok : ¬ Excluded k T X Y x) (hy : y ∈ Y)
    (e : D y x) (q : 4 ≤ entries T Y y) (dy : indeg T y = k)
    (zx : z ∉ X)
    (target : k+7 ≤ indeg T z ∨ (k-8 ≤ entries T Y y ∧ z ∉ Y ∧
      k + entries T X z < indeg T z ∧ 7 ≤ entries T Y z)) : ¬ Flex T D y z := by
  intro yz
  have yx : y ≠ x := fun eq => b.disjoint t x hx (eq ▸ hy)
  have xz : x ≠ z := fun e => zx (e ▸ hx)
  have yn : y ≠ z := fun e => t.1.1 z (e ▸ yz.1)
  obtain ⟨t1,s1,tr1,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y hy,e⟩
  have next : Flex (flip T x y) D y z := ⟨.inr ⟨yz.1,fun e => yx e.1⟩,yz.2⟩
  obtain ⟨tw,sw,tr2,_⟩ := flip_spec t1 s1 next
  have tr := tr1.trans_endpoint tr2 xz
  have dx := upper t b (by omega) x hx
  obtain ⟨dw,fw⟩ := preserve hk hn t f tw tr dx (by rcases target with h|h <;> omega)
  apply fail
  refine ⟨_,tw,sw,fun c => tw.2 x y (c.cross x hx y hy)
    (.inr ⟨.inl ⟨rfl,rfl⟩,fun e => xz e.2⟩),?_⟩
  intro U V c small
  have old : Bad k (flip T x y) U V := by
    refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
    intro i iu j jv
    rcases c.cross i iu j jv with ⟨rfl,rfl⟩|a
    · have us := short hk hn tw c small _ jv (by rw [tr.2.2.2 _ yx yn,dy]; omega)
      exfalso
      rcases target with high|⟨q',zy,out,many⟩
      · have := upper tw c us _ iu
        have := tr.2.2.1
        omega
      exact separator t b f eq hx hy dy q' zx zy out many tw c iu jv (lower tw dw c) us
    exact a.1
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro i iu j jv
  rcases old.cross i iu j jv with ⟨rfl,rfl⟩|a
  · have us := short hk hn tw c small _ jv (by rw [tr.2.1]; omega)
    exfalso
    apply ok ((first hk t (degree t (by omega) f) b f eq hx hy old iu jv us).2 q tw dw fw c ?_)
    intro l lx v ne lv
    have lv' := (lv.resolve_left (fun e => ne e.2)).1
    exact (lv'.resolve_left (fun e => b.disjoint t _ (e.1 ▸ lx) hy)).1
  exact a.1

theorem reduce (hk : 15 ≤ k) (hn : 3*k+1 ≤ n)
    (t : Tournament T) (sub : Subgraph T D) (f : Floor k 7 T)
    (b : Bad k T X Y) (eq : X.length = 7) (fail : ¬ Improves k T D X Y) :
    Stuck k T D X Y := by
  have one := fun {x y} => single (x := x) (y := y) hk hn t sub f b eq fail
  have two := fun {x y z} => double (x := x) (y := y) (z := z) hk hn t sub f b eq fail
  constructor
  · intro x hx y hy e
    exact ⟨(one hx hy e).1,(one hx hy e).2.1⟩
  · intro x hx ok y hy e q
    exact (one hx hy e).2.2 ok q
  · intro x hx ok y hy e q z hz dz
    exact two hx ok hy e q ((one hx hy e).2.2 ok q) (fun a => b.disjoint t z a hz) (.inl dz)
  intro x hx ok y hy e q q' z zx zy out many
  exact two hx ok hy e q ((one hx hy e).2.2 ok q) zx (.inr ⟨q',zy,out,many⟩)

end Spanning.SevenSide
