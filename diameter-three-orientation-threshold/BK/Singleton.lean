module

public import BK.Split

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace BK
variable {n t : ℕ} {G : Graph n} {b x y : V n} {H X I O : Finset (V n)}

lemma universal (budget : cost G H + 4 ≤ 2*X.card)
    (S : Finset (V n)) (hs : 3*X.card + S.card < H.card) :
    ∃ w ∈ H, w ∉ X ∧ w ∉ S ∧ ∀ z ∈ H, z ≠ w → G.adj z w := by
  let A := H.filter fun a => 0 < (miss G H a).card
  have le : A.card ≤ cost G H := by
    apply le_trans _ (partSum G (show A ⊆ H from filter_subset _ _))
    simpa using (sum_le_sum (s := A) (f := fun _ => 1) (g := fun a => (miss G H a).card)
      (fun _ h => (mem_filter.mp h).2))
  obtain ⟨w,wh,wo⟩ := pick (A := H) (B := X ∪ S ∪ A)
    (by have := card_union_le (X ∪ S) A; have := card_union_le X S; omega)
  refine ⟨w,wh,fun h => wo (mem_union_left _ (mem_union_left _ h)),
    fun h => wo (mem_union_left _ (mem_union_right _ h)),?_⟩
  intro z hz ne
  by_contra no
  have m : z ∈ miss G H w := mem_miss.mpr ⟨hz,ne,fun k => no (G.sym k)⟩
  have := card_pos.mpr (show (miss G H w).Nonempty from ⟨z,m⟩)
  exact wo (mem_union_right _ (mem_filter.mpr ⟨wh,this⟩))

lemma singleRoutes {D : Reln n}
    (he : ∀ z, z ∈ H ↔ z ≠ x ∧ z ≠ y) (bh : b ∈ H) (bi : b ∉ I)
    (xy : D x y) (yb : D y b)
    (ix : ∀ i ∈ I, D i x) (xo : ∀ o ∈ O, D x o)
    (toI : ∀ u ∈ H, u ∉ I → ∃ i ∈ I, D u i)
    (fromO : ∀ v ∈ H, v ∉ O → v ≠ b → ∃ o ∈ O, D o v)
    (fast : ∀ u ∈ H, u ∉ I → ∀ v ∈ H, v ∉ O → Two D u v)
    (bo : ∀ v ∈ O, Two D b v) : ∀ u v, Three D u v := by
  have fromX (v) (hv : v ∈ H) : Two D x v := by
    by_cases vo : v ∈ O
    · exact .inr (.inl (xo v vo))
    by_cases vb : v=b
    · subst v; exact .inr (.inr ⟨y,xy,yb⟩)
    obtain ⟨o,ho,e⟩ := fromO v hv vo vb
    exact .inr (.inr ⟨o,xo o ho,e⟩)
  intro u v
  by_cases uv : u=v
  · exact .inl (.inl uv)
  by_cases ux : u=x
  · subst u
    by_cases vy : v=y
    · subst v; exact .inl (.inr (.inl xy))
    exact .inl (fromX v ((he v).mpr ⟨Ne.symm uv,vy⟩))
  by_cases uy : u=y
  · subst u
    refine .inr ⟨b,yb,?_⟩
    by_cases vx : v=x
    · subst v
      obtain ⟨i,hi,e⟩ := toI b bh bi
      exact .inr (.inr ⟨i,e,ix i hi⟩)
    by_cases vo : v ∈ O
    · exact bo v vo
    exact fast b bh bi v ((he v).mpr ⟨vx,Ne.symm uv⟩) vo
  have hu := (he u).mpr ⟨ux,uy⟩
  by_cases ui : u ∈ I
  · refine .inr ⟨x,ix u ui,?_⟩
    by_cases vx : v=x
    · exact .inl vx.symm
    by_cases vy : v=y
    · subst v; exact .inr (.inl xy)
    exact fromX v ((he v).mpr ⟨vx,vy⟩)
  obtain ⟨i,hi,e⟩ := toI u hu ui
  have go : Two D u x := .inr (.inr ⟨i,e,ix i hi⟩)
  by_cases vx : v=x
  · subst v; exact .inl go
  by_cases vy : v=y
  · subst v; exact appendTwo go xy
  by_cases vo : v ∈ O
  · exact appendTwo go (xo v vo)
  exact .inl (fast u hu ui v ((he v).mpr ⟨vx,vy⟩) vo)

/-- The path x → y → b leaves y with only one exit. A universal helper w
lets b reach O within two steps. For all other fast routes request two steps
from H outside I to H outside O, using universal intermediates outside X. -/
lemma singletonLow (hn : RangeOK n t) (he : ∀ z, z ∈ H ↔ z ≠ x ∧ z ≠ y)
    (sz : H.card+2=n) (xy : G.adj x y) (bh : b ∈ H) (yb : G.adj y b)
    (small : 5*(nb G H x).card < n)
    (budget : cost G H + 4 ≤ 2*(nb G H x).card) : Wins G := by
  let X := nb G H x
  have sub : X ⊆ H := filter_subset _ _
  change 5*X.card < n at small
  change cost G H + 4 ≤ 2*X.card at budget
  obtain ⟨I,O,part,dis,bi,_,_,di,doo⟩ := splitAt sub budget b
  have ih : I ⊆ H := fun z h => sub ((part z).mpr (.inl h))
  have oh : O ⊆ H := fun z h => sub ((part z).mpr (.inr h))
  have big := hn.large
  obtain ⟨w,wh,wx,wb,un⟩ := universal (X := X) budget {b} (by simp; omega)
  simp at wb
  have wi : w ∉ I := fun k => wx ((part w).mpr (.inl k))
  have wo : w ∉ O := fun k => wx ((part w).mpr (.inr k))
  let F : Reln n := fun u v => u ∉ I ∧ (
    v ∈ I ∨
    (u ∈ O ∧ v ∉ O ∧ v ≠ b ∧ (v ≠ w ∨ G.adj b u)) ∨
    (u=b ∧ v=w) ∨
    (u=b ∧ v ∈ O ∧ v ≠ b) ∨
    (u=w ∧ v ∈ O ∧ v ≠ b ∧ ¬ G.adj b v))
  have fa : Anti F := by unfold Anti F; grind
  let R : Reln n := fun u v => (u ∈ H ∧ v ∈ H ∧ F u v) ∨
    (u ∈ I ∧ v=x) ∨ (u=x ∧ v ∈ O) ∨ (u=x ∧ v=y) ∨ (u=y ∧ v=b)
  have ne := adjNe xy
  have xi : x ∉ I := fun k => ((he x).mp (ih k)).1 rfl
  have yo : y ∉ O := fun k => ((he y).mp (oh k)).2 rfl
  have bx := ((he b).mp bh).1
  have by' := ((he b).mp bh).2
  have rh : ∀ u ∈ H, ∀ v ∈ H, R u v ↔ F u v := by
    intro u hu v hv
    have := (he u).mp hu
    have := (he v).mp hv
    unfold R; grind
  have ra : Anti R := by
    have xo : x ∉ O := fun k => ((he x).mp (oh k)).1 rfl
    have yi : y ∉ I := fun k => ((he y).mp (ih k)).2 rfl
    unfold Anti R
    unfold Anti at fa
    grind
  obtain ⟨D,ori,r,g⟩ := extend hn G ra (fun u v => u ∈ H ∧ u ∉ I ∧ v ∈ H ∧ v ∉ O) (by
    rintro u v ⟨hu,ui,hv,vo⟩ _ S hs
    let T := insert b (insert w (insert u (insert v S)))
    have tc : T.card ≤ S.card+4 := by
      have := cap v S
      have := cap u (insert v S)
      have := cap w (insert u (insert v S))
      have := cap b (insert w (insert u (insert v S)))
      unfold T; omega
    obtain ⟨c,ch,cx,ct,cu⟩ := universal (X := X) budget T (by have := hn.trials; omega)
    simp [T] at ct
    have ci : c ∉ I := fun k => cx ((part c).mpr (.inl k))
    have co : c ∉ O := fun k => cx ((part c).mpr (.inr k))
    refine ⟨c,by grind,cu u hu (by grind),cu v hv (by grind),?_,?_⟩
    · rw [rh c ch u hu]; unfold F; grind
    · rw [rh v hv c ch]; unfold F; grind)
  have f : ∀ u ∈ H, ∀ v ∈ H, G.adj u v → F u v → D u v :=
    fun u hu v hv e k => r u v e (.inl ⟨hu,hv,k⟩)
  have bw := f b bh w wh (un b bh (Ne.symm wb)) (by unfold F; grind)
  refine ⟨D,ori,singleRoutes (I := I) (O := O) he bh bi
    (r _ _ xy (by simp [R])) (r _ _ yb (by simp [R])) ?_ ?_ ?_ ?_
    (fun u hu ui v hv vo => g u v ⟨hu,ui,hv,vo⟩) ?_⟩
  · exact fun i hi => r _ _ (G.sym (mem_nb.mp ((part i).mpr (.inl hi))).2) (by simp [R,hi])
  · exact fun o ho => r _ _ (mem_nb.mp ((part o).mpr (.inr ho))).2 (by simp [R,ho])
  · intro u hu ui
    obtain ⟨i,hi,e⟩ := di u hu ui
    exact ⟨i,hi,f _ hu _ (ih hi) e ⟨ui,.inl hi⟩⟩
  · intro v hv vo vb
    by_cases vw : v=w
    · subst v
      by_cases bo : b ∈ O
      · exact ⟨b,bo,bw⟩
      obtain ⟨o,ho,e⟩ := doo b bh bo
      exact ⟨o,ho,f _ (oh ho) _ wh (un o (oh ho) (by grind)) (by unfold F; grind)⟩
    obtain ⟨o,ho,e⟩ := doo v hv vo
    exact ⟨o,ho,f _ (oh ho) _ hv (G.sym e) (by unfold F; grind)⟩
  · intro v vo
    by_cases vb : v=b
    · exact .inl vb.symm
    by_cases e : G.adj b v
    · exact .inr (.inl (f _ bh _ (oh vo) e (by unfold F; grind)))
    exact .inr (.inr ⟨w,bw,f _ wh _ (oh vo) (G.sym (un v (oh vo) (by grind)))
      (by unfold F; grind)⟩)
