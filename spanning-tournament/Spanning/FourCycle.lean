module

public import Spanning.FiveSideRepair
public import Spanning.UniformSweep

@[expose] public section
namespace Spanning.FourCycle
open Classical
variable {n k : Nat} {T W : Digraph n} {X Y U V L : List (Fin n)} {x y z : Fin n}

private theorem row (tw : Tournament W) (c : Bad k W U V)
    (deg : ∀ i, k ≤ indeg W i) (i) (hi : i ∈ U)
    (nd : L.Nodup) (del : ∀ p ∈ L, p ∉ U ∧ p ∉ V ∧ W i p) :
    entries (rev W) U i + 2 + L.length ≤ U.length := by
  have nd' : (L ++ V).Nodup := List.nodup_append.mpr
    ⟨nd,c.ny,fun p hp _ h e => (del p hp).2.1 (e.symm ▸ h)⟩
  have le := five_wins_bound tw c.nx nd' (by
    intro p hp h
    exact (List.mem_append.mp h).elim (fun l => (del p l).1 hp) (c.disjoint tw p hp))
    i (fun p h => (List.mem_append.mp h).elim (fun l => (del p l).2.2) (c.cross i hi p))
  rw [List.length_append] at le
  have := deg i
  have := c.size
  omega

private theorem cost (tw : Tournament W) (c : Bad k W U V)
    (deg : ∀ i, k ≤ indeg W i) (lo : 3 ≤ U.length) (hi : U.length ≤ 4)
    (hx : x ∈ U) (tight : ∀ i ∈ U, i ≠ x → ∃ p, p ∉ U ∧ p ∉ V ∧ W i p) : False := by
  let g := entries (rev W) U
  let a := U.length-3
  have sum (P : List (Fin n)) (nd : P.Nodup) (sub : P ⊆ U) :
      (P.map g).sum ≤ a*P.length + (if x ∈ P then 1 else 0) := by
    induction P with
    | nil => simp
    | cons p P ih =>
      obtain ⟨np,nP⟩ := List.nodup_cons.mp nd
      have le := ih nP (fun i h => sub (List.mem_cons_of_mem _ h))
      have pu : p ∈ U := sub (by simp)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,List.mem_cons]
      by_cases e : p = x
      · subst p
        have cap := row tw c deg x hx (L := []) (by simp) (by simp)
        change g x + 2 + 0 ≤ U.length at cap
        simp [np] at le ⊢
        unfold a at *
        omega
      obtain ⟨q,hq⟩ := tight p pu e
      have cap := row tw c deg p pu (L := [q]) (by simp) (by simpa)
      change g p + 2 + 1 ≤ U.length at cap
      simp only [Ne.symm e,false_or]
      unfold a at *
      omega
  have total : 2*(U.map g).sum + U.length = U.length*U.length :=
    internal_count (rev_tournament tw) c.nx
  have aux := sum U c.nx (fun _ h => h)
  simp only [hx,ite_true,a] at aux
  have cases : U.length = 3 ∨ U.length = 4 := by omega
  rcases cases with e|e <;> rw [e] at total aux <;> omega

private theorem x_cross (t : Tournament T) (tw : Tournament W)
    (b : Bad k T X Y) (f : Floor k X.length T) (eq : X.length = 4)
    (c : Bad k W U V) (deg : ∀ i, k ≤ indeg W i)
    (lo : 3 ≤ U.length) (hi : U.length ≤ 4)
    (hx : x ∈ X) (xu : x ∈ U) (one : entries T X x = 1)
    (low : ∀ j, j ∉ X → j ∉ Y → T j x)
    (hy : y ∈ Y) (yu : y ∉ U) (_zx : z ∉ X) (_zy : z ∉ Y)
    (zv : z ∈ V) (all : ∀ i ∈ X, T z i)
    (old : ∀ i ∈ U, i ≠ x → ∀ j ∈ V, T i j)
    (keep : ∀ j, j ≠ y → T x j → W x j) : False := by
  have outside (p) (hp : p ∈ U) (ne : p ≠ x) : p ∉ X :=
    fun e => t.2 _ _ (all p e) (old p hp ne z zv)
  by_cases meet : ∃ p ∈ U, p ∈ Y
  · obtain ⟨p,hp,py⟩ := meet
    have ne : p ≠ x := fun e => b.disjoint t x hx (e ▸ py)
    let A := (X.erase x).filter fun i => !decide (T i x)
    have count : 2 ≤ A.length := by
      have h := (List.filter_append_perm (fun i => decide (T i x)) (X.erase x)).length_eq
      rw [List.length_append,List.length_erase_of_mem hx] at h
      have le := entries_le T (b.nx.erase x) (X := X) List.erase_subset x
      unfold entries at le one
      unfold A
      omega
    have cap := row tw c deg x xu ((b.nx.erase x).filter (fun i => !decide (T i x))) (by
      intro i hi
      obtain ⟨a,e⟩ := List.mem_filter.mp hi
      obtain ⟨ix,mem⟩ := b.nx.mem_erase_iff.mp a
      simp at e
      exact ⟨fun h => outside i h ix mem,fun h => t.2 _ _ (b.cross i mem p py) (old p hp ne i h),
        keep i (fun h => b.disjoint t i mem (h.symm ▸ hy)) ((t.1.2 x i ix.symm).resolve_right e)⟩)
    have pos : 0 < entries (rev W) U x := List.length_pos_of_mem (a := p)
      (List.mem_filter.mpr ⟨hp,decide_eq_true (keep p (fun e => yu (e ▸ hp)) (b.cross x hx p py))⟩)
    change entries (rev W) U x + 2 + A.length ≤ U.length at cap
    omega
  exact Uniform.shrink f c (by omega) lo x x xu (c.disjoint tw x xu) old
    (fun p hp ne => low p (outside p hp ne) (fun e => meet ⟨p,hp,e⟩))

private theorem z_cross (t : Tournament T) (tw : Tournament W)
    (b : Bad k T X Y) (eq : X.length = 4)
    (c : Bad k W U V) (deg : ∀ i, k ≤ indeg W i)
    (lo : 3 ≤ U.length) (hi : U.length ≤ 4)
    (hx : x ∈ X) (xu : x ∉ U) (xv : x ∉ V)
    (low : ∀ j, j ∉ X → j ∉ Y → T j x)
    (zx : z ∉ X) (zy : z ∉ Y) (zu : z ∈ U)
    (all : ∀ i ∈ X.erase x, W z i)
    (keep : ∀ i, i ≠ z → ∀ j, T i j → j ≠ z → i ≠ x → W i j) : False := by
  have bound (P : List (Fin n)) (nd : P.Nodup)
      (dis : ∀ i ∈ X.erase x, i ∉ P) (wins : ∀ i ∈ P, W z i) :
      P.length + 3 + k < n := by
    have np : (X.erase x ++ P).Nodup := List.nodup_append.mpr
      ⟨b.nx.erase x,nd,fun i h j hj e => dis i h (e.symm ▸ hj)⟩
    have le := five_wins_bound tw (X := []) (by simp) np (by simp) z
      (fun i h => (List.mem_append.mp h).elim (all i) (wins i))
    rw [List.length_append,List.length_erase_of_mem hx] at le
    have := deg z
    omega
  have noY (p) (hp : p ∈ U) (py : p ∈ Y) : False := by
    have le := bound V c.ny (by
      intro i hi iv
      obtain ⟨ne,ix⟩ := b.nx.mem_erase_iff.mp hi
      exact tw.2 _ _ (keep i (fun e => zx (e ▸ ix)) p (b.cross i ix p py)
        (fun e => zy (e ▸ py)) ne) (c.cross p hp i iv)) (c.cross z zu)
    have := c.size
    omega
  have prey : ∃ p ∈ Y, W p z := by
    apply Classical.byContradiction
    intro fail
    have le := bound Y b.ny (fun i hi => b.disjoint t i (b.nx.mem_erase_iff.mp hi).2)
      (fun i hi => (tw.1.2 z i (fun e => zy (e.symm ▸ hi))).resolve_right
        (fun e => fail ⟨i,hi,e⟩))
    have := b.size
    omega
  obtain ⟨p,py,pz⟩ := prey
  apply cost tw c deg lo hi zu
  intro i h ne
  by_cases ix : i ∈ X
  · exact ⟨p,fun u => noY p u py,fun v => tw.2 _ _ pz (c.cross z zu p v),
      keep i ne p (b.cross i ix p py) (fun e => zy (e ▸ py)) (fun e => xu (e ▸ h))⟩
  exact ⟨x,xu,xv,keep i ne x (low i ix (noY i h)) (fun e => zx (e ▸ hx)) (fun e => xu (e ▸ h))⟩

theorem cycle_repair {D : Digraph n} (hk : 13 ≤ k) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (f : Floor k X.length T) (eq : X.length = 4)
    (big : 2*k ≤ Y.length) (nl : L.Nodup) (sub : L ⊆ X) (ll : 2 ≤ L.length)
    (low : ∀ i ∈ L, indeg T i = k ∧ entries T X i = 1 ∧ ∀ j, j ∉ X → j ∉ Y → T j i)
    (hl : x ∈ L) (hy : y ∈ Y) (e : D y x) (q : 2 ≤ entries T Y y)
    (zx : z ∉ X) (zy : z ∉ Y) (yz : Flex T D y z) (xz : D x z) (all : ∀ i ∈ X, T z i) :
    ∃ W : Digraph n, Minimum W D ∧ ¬ Bad k W X Y ∧
      ∀ U V, Bad k W U V → min U.length V.length ≤ X.length → Bad k T U V := by
  have hx := sub hl
  have a : Flex T D x y := ⟨b.cross x hx y hy,e⟩
  obtain ⟨W,mw,same,wy,wx,wz,change⟩ := Ten.cycle_move m a yz ⟨all x hx,xz⟩
  have tw := mw.1
  have sem := minimum_semidegree (k := k) (by omega) (by omega) d h mw
  have deg := fun i => (sem i).1
  have dx := (low x hl).1
  have dy := reachable_bound m (Reach.step (.refl (by simp)) a (by simp) : Reach (Flex T D) [] x y)
  have dz := reachable_bound m (Reach.step (.step (.refl (by simp)) a (by simp)) yz (by simp) :
    Reach (Flex T D) [] x z)
  have yx := b.dual.disjoint (rev_tournament m.1) y hy
  refine ⟨W,mw,fun c => tw.2 _ _ wy (c.cross x hx y hy),?_⟩
  intro U V c small
  have lo := ((floor_of_degree (k := k) (l := 0) tw sem) _ _ c).1
  have short (i) (iv : i ∈ V) (di : indeg T i ≤ k+1) : U.length ≤ 4 := by
    have le : U.length ≤ indeg W i := by
      rw [indeg_eq_filter]
      exact c.nx.length_le_of_subset (fun j hj => List.mem_filter.mpr
        ⟨List.mem_finRange j,decide_eq_true (c.cross j hj i iv)⟩)
    rw [same] at le
    have := c.size
    omega
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro i hi j hj
  rcases change _ _ (c.cross i hi j hj) with old|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact old
  · have zu : z ∉ U := fun e => tw.2 _ _ wx (c.cross _ e _ hj)
    have zv : z ∉ V := fun e => tw.2 _ _ wz (c.cross _ hi _ e)
    have cf : Bad k (flip T j i) U V := by
      refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
      intro p pu r rv
      rcases change _ _ (c.cross p pu r rv) with o|o|o|o
      · exact .inr ⟨o,fun a => c.disjoint tw j (a.1 ▸ pu) hj⟩
      · exact .inl o
      · exact False.elim (zv (o.2 ▸ rv))
      exact False.elim (zu (o.1 ▸ pu))
    exact (small_flip_aux m.1 b f (by omega) big nl ll sub (fun p hp => (low p hp).2.2)
      hl hy q (.inr (by omega)) cf small).cross _ hi _ hj
  · exfalso
    have yu : y ∉ U := fun e => tw.2 _ _ wz (c.cross y e j hj)
    apply x_cross m.1 tw b f eq c deg lo (short j hj (by omega)) hx hi (low i hl).2.1
      (low i hl).2.2 hy yu zx zy hj all
    · intro p pu ne r rv
      rcases change _ _ (c.cross p pu r rv) with o|o|o|o
      · exact o
      · exact False.elim (yu (o.1 ▸ pu))
      · exact False.elim (ne o.1)
      exact False.elim (c.disjoint tw j (o.1 ▸ pu) hj)
    intro p ne ip
    apply (tw.1.2 i p (fun e => m.1.1.1 p (e ▸ ip))).resolve_right
    intro pi
    rcases change _ _ pi with o|o|o|o
    · exact m.1.2 _ _ ip o
    · exact ne o.1
    · exact zx (o.2 ▸ hx)
    exact yx (o.2 ▸ hx)
  · exfalso
    have xu : x ∉ U := fun e => tw.2 _ _ wy (c.cross _ e _ hj)
    have xv : x ∉ V := fun e => tw.2 _ _ wx (c.cross _ hi _ e)
    apply z_cross m.1 tw b eq c deg lo (short j hj (by omega)) hx xu xv (low x hl).2.2 zx zy hi
    · intro p hp
      obtain ⟨ne,px⟩ := b.nx.mem_erase_iff.mp hp
      apply (tw.1.2 i p (fun e => zx (e.symm ▸ px))).resolve_right
      intro pi
      rcases change _ _ pi with o|o|o|o
      · exact m.1.2 _ _ (all p px) o
      · exact yx (o.1 ▸ px)
      · exact ne o.1
      exact zx (o.1 ▸ px)
    intro p ne r pr ri px
    apply (tw.1.2 p r (fun e => m.1.1.1 r (e ▸ pr))).resolve_right
    intro rp
    rcases change _ _ rp with o|o|o|o
    · exact m.1.2 _ _ pr o
    · exact px o.2
    · exact ne o.2
    exact ri o.1

end Spanning.FourCycle
