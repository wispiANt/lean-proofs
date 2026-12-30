module

public import Spanning.MarkedRecursion
public import Spanning.Middle

@[expose] public section
namespace Spanning
variable {n k a : Nat} {D T : Digraph n} {X Y : List (Fin n)}

/-- At the first possible side size even one redundant separator place
would allow a smaller obstruction. -/
theorem full_size (b : Bad k T X Y) (f : Floor k X.length T) (two : 2 ≤ X.length) :
    X.length + Y.length + k = n+1 := by
  have := b.size
  by_cases eq : X.length + Y.length + k = n+1
  · exact eq
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos b.lx
  have len := List.length_erase_of_mem hx
  have bad : Bad k T (X.erase x) Y :=
    ⟨b.nx.erase _,b.ny,by omega,b.ly,by omega,
      fun i hi => b.cross i (List.mem_of_mem_erase hi)⟩
  have := (f _ _ bad).1
  omega

private theorem marked_edge (t : Tournament T) (h : Strong D (2*k-1))
    (b : Bad k T X Y) (f : Floor k X.length T) (z : Fin n)
    (hk : 5 ≤ k) (lo : 5*k ≤ 2*n) (hi : 2*n ≤ 5*k+1) (large : k+2 ≤ 2*X.length) :
    ∃ x ∈ X, ∃ y ∈ Y, D y x ∧ x ≠ z ∧ y ≠ z ∧
      k < Y.length + entries (rev T) X x ∧ k < X.length + entries T Y y ∧
      Y.length ≤ X.length + entries T Y y := by
  have size := full_size b f (by omega)
  have side := (f _ _ b).2
  obtain ⟨P,np,lp,gp⟩ := good_tails (g := k-Y.length) t b f (by omega)
  obtain ⟨Q,nq,lq,gq⟩ := good_tails_at (g := k-X.length) (rev_tournament t) b.dual
    f.dual (by omega) (by omega)
  have dis (i) (pi : i ∈ P) (qi : i ∈ Q) :=
    b.disjoint t i (gp i pi).1 (gq i qi).1
  have bound (L : List (Fin n)) : L.length ≤ (L.erase z).length + 1 := by
    by_cases hz : z ∈ L
    · rw [List.length_erase_of_mem hz]
      omega
    rw [List.erase_of_not_mem hz]
    omega
  have one := bound P
  have two := bound Q
  have total : P.length + Q.length ≤ (P.erase z).length + (Q.erase z).length + 1 := by
    by_cases zp : z ∈ P
    · rw [List.erase_of_not_mem (dis z zp)]
      omega
    rw [List.erase_of_not_mem zp]
    omega
  have apart (i) (pi : i ∈ P.erase z) (qi : i ∈ Q.erase z) :=
    dis i (List.mem_of_mem_erase pi) (List.mem_of_mem_erase qi)
  have nd : (P.erase z ++ Q.erase z).Nodup :=
    List.nodup_append.mpr ⟨np.erase _,nq.erase _,fun i hi _ hj e => apart i hi (e.symm ▸ hj)⟩
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_gt (show n < (P.erase z).length + (Q.erase z).length + (2*k-1) by omega)
  apply separated h nd (by omega) (by omega) apart
  intro y hy x hx e
  obtain ⟨xz,px⟩ := np.mem_erase_iff.mp hx
  obtain ⟨yz,qy⟩ := nq.mem_erase_iff.mp hy
  obtain ⟨xx,win⟩ := gp x px
  obtain ⟨yy,loss⟩ := gq y qy
  change k-X.length < entries T Y y at loss
  exact no ⟨x,xx,y,yy,e,xz,yz,by omega⟩

private theorem rev_mark {z : Fin n} (m : Mark T k z) : Mark (rev T) k z :=
  fun r hr => (m r hr).symm

/-- Large semidegrees certify a mark even for deletion lists with repetitions. -/
theorem mark_of_degree {z : Fin n} (left : k < indeg T z) (right : k < indeg (rev T) z) :
    Mark T k z := by
  classical
  intro r hr
  have survives (U : Digraph n) (large : k < indeg U z) : ∃ i, i ∉ r ∧ U i z := by
    rw [indeg_eq_filter] at large
    apply Classical.byContradiction
    intro no
    have sub : (List.finRange n).filter (fun i => decide (U i z)) ⊆ r := by
      intro i hi
      exact Classical.byContradiction fun miss =>
        no ⟨i,miss,of_decide_eq_true (List.mem_filter.mp hi).2⟩
    have := List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _) sub
    omega
  exact ⟨survives T left,survives (rev T) right⟩

private theorem marked_move {z : Fin n} (t : Tournament T) (sub : Subgraph T D)
    (h : Strong D (2*k-1)) (m : Mark T k z) (b : Bad k T X Y) (f : Floor k X.length T)
    (hk : 5 ≤ k) (lo : 5*k ≤ 2*n) (hi : 2*n ≤ 5*k+1) (big : k+2 ≤ 2*X.length) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Mark V k z ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ X.length → Bad k T P Q := by
  obtain ⟨x,hx,y,hy,e,xz,yz,p,q,extra⟩ := marked_edge t h b f z hk lo hi big
  obtain ⟨tv,vs,_,fixed⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y hy,e⟩
  refine ⟨_,tv,vs,?_,fun c => tv.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),
    fun _ _ => safe_flip t b f hx hy p q (.inr extra)⟩
  intro r hr
  obtain ⟨⟨u,hu,uz⟩,⟨v,hv,zv⟩⟩ := m r hr
  have away := And.intro (Ne.symm xz) (Ne.symm yz)
  exact ⟨⟨u,hu,(fixed u z (.inr away)).mpr uz⟩,⟨v,hv,(fixed z v (.inl away)).mpr zv⟩⟩

private theorem marked_finish {z : Fin n} (hk : 5 ≤ k) (lo : 5*k ≤ 2*n)
    (hi : 2*n ≤ 5*k+1) (h : Strong D (2*k-1)) (t : Tournament T) (sub : Subgraph T D)
    (m : Mark T k z) (f : Floor k a T) (big : k+2 ≤ 2*a) : MarkedSolution D k z := by
  have step (j : Nat) :
      ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Mark V k z ∧ Floor k (a+j) V := by
    induction j with
    | zero => exact ⟨T,t,sub,m,f⟩
    | succ j ih =>
      obtain ⟨W,tw,sw,mw,fw⟩ := ih
      apply raise_floor_with (G := fun U => Mark U k z) mw tw sw fw
      intro U X Y tu su mu fu b eq
      by_cases xy : X.length ≤ Y.length
      · rw [Nat.min_eq_left xy] at eq
        rw [← eq] at fu ⊢
        exact marked_move tu su h mu b fu hk lo hi (by omega)
      rw [Nat.min_eq_right (by omega)] at eq
      rw [← eq] at fu ⊢
      obtain ⟨V,tv,sv,mv,gone,safe⟩ := marked_move (rev_tournament tu)
        (rev_subgraph su) (rev_strong h) (rev_mark mu) b.dual fu.dual hk lo hi (by omega)
      refine ⟨rev V,rev_tournament tv,rev_subgraph sv,rev_mark mv,fun c => gone c.dual,?_⟩
      intro P Q c bound
      exact (safe Q P c.dual (by rwa [Nat.min_comm])).dual
  obtain ⟨V,tv,sv,mv,fv⟩ := step (n+1)
  refine ⟨V,tv,sv,strong_of_floor tv (by omega) ?_,mv⟩
  intro P Q b
  obtain ⟨l,r⟩ := fv P Q b
  omega

/-- At the first middle order a degree minimizer has a mark at every
vertex. Preserve the requested one by keeping both flip endpoints away. -/
theorem marked_middle (hk : 5 ≤ k) (lo : 5*k ≤ 2*n) (hi : 2*n ≤ 5*k+1)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (z : Fin n) : MarkedSolution D k z := by
  obtain ⟨T,m⟩ := exists_minimum d
  have bound := extended_degree (l := (k-1)/4) (by omega) (by omega) (by omega) d h m
  obtain ⟨left,right⟩ := bound z
  have mark : Mark T k z := mark_of_degree (by omega) (by omega)
  exact marked_finish hk lo hi h m.1 m.2.1 mark (floor_of_degree m.1 bound) (by omega)

end Spanning
