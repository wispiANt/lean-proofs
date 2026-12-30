module

public import Spanning.TenSaturation
public import Spanning.TenStable

@[expose] public section
namespace Spanning
namespace Ten
variable {n : Nat} {T D : Digraph n} {X Y : List (Fin n)} {x y z : Fin n}

/-- Reverse a flexible directed triangle. The endpoints of the three
single flips each gain and lose one unit of indegree. -/
theorem cycle_move (m : Minimum T D)
    (a : Flex T D x y) (b : Flex T D y z) (c : Flex T D z x) :
    ∃ W : Digraph n, Minimum W D ∧ (∀ i, indeg W i = indeg T i) ∧ W y x ∧ W x z ∧ W z y ∧
      ∀ i j, W i j → T i j ∨ (i = y ∧ j = x) ∨ (i = x ∧ j = z) ∨ (i = z ∧ j = y) := by
  have xy : x ≠ y := fun e => m.1.1.1 y (e ▸ a.1)
  have yz : y ≠ z := fun e => m.1.1.1 z (e ▸ b.1)
  have zx : z ≠ x := fun e => m.1.1.1 x (e ▸ c.1)
  obtain ⟨t₁,s₁,r₁,_⟩ := flip_spec m.1 m.2.1 a
  have e₂ : Flex (flip T x y) D y z := ⟨.inr ⟨b.1,fun e => xy e.1.symm⟩,b.2⟩
  obtain ⟨t₂,s₂,r₂,_⟩ := flip_spec t₁ s₁ e₂
  have e₃ : Flex (flip (flip T x y) y z) D z x :=
    ⟨.inr ⟨.inr ⟨c.1,fun e => zx e.1⟩,fun e => yz e.1.symm⟩,c.2⟩
  obtain ⟨t₃,s₃,r₃,_⟩ := flip_spec t₂ s₂ e₃
  let W := flip (flip (flip T x y) y z) z x
  have same (i) : indeg W i = indeg T i := by
    unfold W
    obtain ⟨_,a₁,a₂,a₃⟩ := r₁
    obtain ⟨_,b₁,b₂,b₃⟩ := r₂
    obtain ⟨_,c₁,c₂,c₃⟩ := r₃
    by_cases ix : i = x
    · subst i
      rw [b₃ x xy (Ne.symm zx)] at c₂
      omega
    by_cases iy : i = y
    · subst i
      rw [c₃ y yz (Ne.symm xy)]
      omega
    by_cases iz : i = z
    · subst i
      rw [a₃ z zx (Ne.symm yz)] at b₂
      omega
    rw [c₃ i iz ix,b₃ i iy iz,a₃ i ix iy]
  have cost : potential W = potential T := by simp only [potential,same]
  refine ⟨W,⟨t₃,s₃,fun U tu su => cost.symm ▸ m.2.2 U tu su⟩,same,?_,?_,?_,?_⟩
  · exact .inr ⟨.inr ⟨.inl ⟨rfl,rfl⟩,fun e => zx e.2.symm⟩,fun e => yz e.1⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨.inl ⟨rfl,rfl⟩,fun e => xy e.2.symm⟩
  intro i j arc
  rcases arc with e|⟨e,_⟩
  · exact .inr (.inr (.inl e))
  rcases e with e|⟨e,_⟩
  · exact .inr (.inr (.inr e))
  exact e.elim (fun f => .inr (.inl f)) (fun f => .inl f.1)

private theorem repair (hn : 36 ≤ n) (d : Semicomplete D) (h : Strong D 19)
    (m : Minimum T D) (f : Floor 10 3 T) (b : Bad 10 T X Y) (lx : X.length = 3) :
    ∃ W : Digraph n, Minimum W D ∧ ¬ Bad 10 W X Y ∧
      ∀ U V, Bad 10 W U V → min U.length V.length ≤ 3 → Bad 10 T U V := by
  have deg := minimum_indeg (k := 10) (by decide) (by omega) d h m
  obtain ⟨low,sep,_⟩ := info m.1 deg b f lx
  obtain ⟨x,hx,y,hy,yx,choice⟩ := triangle_choice hn d h m b lx low sep
  have arc : Flex T D x y := ⟨b.cross x hx y hy,yx⟩
  have dx := (low x hx).1
  suffices move : ∃ W : Digraph n, Minimum W D ∧ W y x ∧
      indeg W x ≤ 11 ∧ indeg W y ≤ 11 ∧ Changes T W X Y x y by
    obtain ⟨W,mw,wy,le,le',change⟩ := move
    have dw := minimum_semidegree (k := 10) (by decide) (by omega) d h mw
    exact ⟨W,mw,fun c => mw.1.2 x y (c.cross x hx y hy) wy,
      fun _ _ => stable hn m.1 mw.1 b lx hx hy low sep dw le le' change⟩
  rcases choice with dy|⟨dy,z,zx,zy,dz,yz,back,forward⟩
  · obtain ⟨t,s,tr,_⟩ := flip_spec m.1 m.2.1 arc
    have cost := transfer_potential tr
    have best : Minimum (flip T x y) D := by
      refine ⟨t,s,?_⟩
      intro U tu su
      have := m.2.2 U tu su
      omega
    have := tr.2.1
    have := tr.2.2.1
    refine ⟨_,best,.inl ⟨rfl,rfl⟩,by omega,by omega,?_⟩
    intro i j e
    exact e.elim (fun f => .inr (.inl f)) (fun f => .inl f.1)
  obtain ⟨W,mw,same,w,_,_,arcs⟩ := cycle_move m arc (z := z) ⟨yz,back⟩ ⟨sep z zx zy x hx,forward⟩
  have high : High W X Y z := ⟨zx,zy,(same z).trans dz⟩
  refine ⟨W,mw,w,by rw [same,dx]; decide,by rw [same,dy]; decide,?_⟩
  intro i j e
  rcases arcs i j e with old|r|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl old
  · exact .inr (.inl r)
  · exact .inr (.inr (.inl ⟨rfl,high⟩))
  · exact .inr (.inr (.inr ⟨high,rfl⟩))

end Ten

theorem ten_triangle {n : Nat} {T D : Digraph n} (hn : 36 ≤ n) (d : Semicomplete D)
    (h : Strong D 19) (m : Minimum T D) (f : Floor 10 3 T) :
    ∃ V, Minimum V D ∧ Floor 10 4 V := by
  suffices ∃ V, Tournament V ∧ Subgraph V D ∧ Minimum V D ∧ Floor 10 4 V by
    obtain ⟨V,_,_,mv,fv⟩ := this
    exact ⟨V,mv,fv⟩
  apply raise_floor_with (G := fun V => Minimum V D) m m.1 m.2.1 f
  intro U X Y _ _ mu fu b eq
  by_cases x : X.length = 3
  · obtain ⟨V,mv,gone,safe⟩ := Ten.repair hn d h mu fu b x
    exact ⟨V,mv.1,mv.2.1,mv,gone,safe⟩
  have dr : Semicomplete (rev D) := ⟨d.1,fun i j ne => (d.2 i j ne).symm⟩
  obtain ⟨V,mv,gone,safe⟩ := Ten.repair hn dr (rev_strong h) (rev_minimum mu)
    fu.dual b.dual (by omega)
  exact ⟨rev V,rev_tournament mv.1,rev_subgraph mv.2.1,rev_minimum mv,fun c => gone c.dual,
    fun P Q c small => (safe Q P c.dual (by rwa [Nat.min_comm])).dual⟩

end Spanning
