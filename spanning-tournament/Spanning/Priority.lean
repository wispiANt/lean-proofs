module

public import Spanning.Blocks

@[expose] public section
namespace Spanning
open Classical
variable {n k a : Nat} {D T : Digraph n}

/-- One pass through a finite list suffices when fixing an issue cannot
create any new issue in that class. Repeated entries need no special care. -/
private theorem sweep {α β : Type} (ok : α → Prop) (issue : α → β → Prop)
    (step : ∀ u, ok u → ∀ p, issue u p →
      ∃ v, ok v ∧ ¬ issue v p ∧ ∀ q, issue v q → issue u q)
    (u : α) (hu : ok u) (L : List β) :
    ∃ v, ok v ∧ (∀ p ∈ L, ¬ issue v p) ∧ ∀ q, issue v q → issue u q := by
  induction L generalizing u with
  | nil => exact ⟨u,hu,by simp,fun _ h => h⟩
  | cons p l ih =>
    obtain ⟨w,hw,fixed,keep⟩ :
        ∃ w, ok w ∧ ¬ issue w p ∧ ∀ q, issue w q → issue u q := by
      by_cases hp : issue u p
      · exact step u hu p hp
      · exact ⟨u,hu,hp,fun _ h => h⟩
    obtain ⟨v,hv,done,back⟩ := ih w hw
    refine ⟨v,hv,?_,fun q h => keep q (back q h)⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact fun h => fixed (back _ h)
    · exact done q h

private def sides (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | m+1 => [] :: (List.finRange n).flatMap fun v => (sides n m).map (v :: ·)

private theorem side_mem (L : List (Fin n)) (nd : L.Nodup) : L ∈ sides n n := by
  have sub : L ⊆ List.finRange n := fun i _ => List.mem_finRange i
  have le := nd.length_le_of_subset sub
  rw [List.length_finRange] at le
  suffices all : ∀ m, ∀ R : List (Fin n), R.length ≤ m → R ∈ sides n m from all n L le
  intro m
  induction m with
  | zero =>
    intro R small
    cases R <;> simp_all [sides]
  | succ m ih =>
    intro R small
    rw [sides]
    cases R with
    | nil => exact List.mem_cons.mpr (.inl rfl)
    | cons v r =>
      rw [List.length_cons] at small
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨v,List.mem_finRange v,
        List.mem_map.mpr ⟨r,ih r (by omega),rfl⟩⟩))

/-- Eliminate all bad partitions of minimum side size a. The local repair
only has to preserve the absence of smaller or equal obstructions. -/
theorem raise_floor_with {G : Digraph n → Prop} (gt : G T) (t : Tournament T) (sub : Subgraph T D) (f : Floor k a T)
    (improve : ∀ {U : Digraph n} {X Y : List (Fin n)}, Tournament U → Subgraph U D → G U →
      Floor k a U → Bad k U X Y → min X.length Y.length = a →
      ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ G V ∧ ¬ Bad k V X Y ∧
        ∀ P Q, Bad k V P Q → min P.length Q.length ≤ a → Bad k U P Q) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ G V ∧ Floor k (a+1) V := by
  let ok := fun U => Tournament U ∧ Subgraph U D ∧ G U ∧ Floor k a U
  let issue := fun U (p : List (Fin n) × List (Fin n)) =>
    Bad k U p.1 p.2 ∧ min p.1.length p.2.length ≤ a
  have step (U) (hu : ok U) (p) (problem : issue U p) :
      ∃ V, ok V ∧ ¬ issue V p ∧ ∀ q, issue V q → issue U q := by
    obtain ⟨tu,su,gu,fu⟩ := hu
    obtain ⟨bad,small⟩ := problem
    obtain ⟨lx,ly⟩ := fu _ _ bad
    obtain ⟨V,tv,sv,gv,fixed,keep⟩ := improve tu su gu fu bad (by omega)
    have fv : Floor k a V := by
      intro X Y b
      by_cases le : min X.length Y.length ≤ a
      · exact fu X Y (keep X Y b le)
      · omega
    exact ⟨V,⟨tv,sv,gv,fv⟩,fun h => fixed h.1,fun q h => ⟨keep _ _ h.1 h.2,h.2⟩⟩
  let all := (sides n n).flatMap fun X => (sides n n).map fun Y => (X,Y)
  obtain ⟨V,⟨tv,sv,gv,_⟩,done,_⟩ := sweep ok issue step T ⟨t,sub,gt,f⟩ all
  refine ⟨V,tv,sv,gv,?_⟩
  intro X Y bad
  have mem : (X,Y) ∈ all := List.mem_flatMap.mpr ⟨X,side_mem X bad.nx,
    List.mem_map.mpr ⟨Y,side_mem Y bad.ny,rfl⟩⟩
  have large : ¬ min X.length Y.length ≤ a := fun h => done (X,Y) mem ⟨bad,h⟩
  omega

theorem raise_floor (t : Tournament T) (sub : Subgraph T D) (f : Floor k a T)
    (improve : ∀ {U : Digraph n} {X Y : List (Fin n)}, Tournament U → Subgraph U D →
      Floor k a U → Bad k U X Y → min X.length Y.length = a →
      ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ ¬ Bad k V X Y ∧
        ∀ P Q, Bad k V P Q → min P.length Q.length ≤ a → Bad k U P Q) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Floor k (a+1) V := by
  have step := raise_floor_with (G := fun _ => True) trivial t sub f
  suffices ∃ V, Tournament V ∧ Subgraph V D ∧ True ∧ Floor k (a+1) V by
    obtain ⟨V,tv,sv,_,fv⟩ := this
    exact ⟨V,tv,sv,fv⟩
  apply step
  intro U X Y tu su _ fu b eq
  obtain ⟨V,tv,sv,gone,safe⟩ := improve tu su fu b eq
  exact ⟨V,tv,sv,trivial,gone,safe⟩

/-- A failed surviving cut would give a bad pair on opposite sides. -/
theorem strong_of_floor (t : Tournament T) (order : k < n) (f : Floor k (n+1) T) :
    Strong T k := by
  refine strong_iff_cuts.mpr ⟨order,?_⟩
  intro s _ hs A x y hx hy ax ay
  apply Classical.byContradiction
  intro fail
  let X := (List.finRange n).filter fun z => decide (z ∉ s ∧ ¬ A z)
  let Y := (List.finRange n).filter fun z => decide (z ∉ s ∧ A z)
  have mx (z) : z ∈ X ↔ z ∉ s ∧ ¬ A z := by simp [X,List.mem_finRange]
  have my (z) : z ∈ Y ↔ z ∉ s ∧ A z := by simp [Y,List.mem_finRange]
  have nx : X.Nodup := (List.nodup_finRange n).filter _
  have ny : Y.Nodup := (List.nodup_finRange n).filter _
  have sub : List.finRange n ⊆ X ++ Y ++ s := by
    intro z _
    simp only [List.mem_append,mx,my]
    grind
  have count := (List.nodup_finRange n).length_le_of_subset sub
  simp only [List.length_finRange,List.length_append] at count
  have b : Bad k T X Y := by
    refine ⟨nx,ny,List.length_pos_of_mem ((mx y).mpr ⟨hy,ay⟩),
      List.length_pos_of_mem ((my x).mpr ⟨hx,ax⟩),by omega,?_⟩
    intro u hu v hv
    obtain ⟨us,au⟩ := (mx u).mp hu
    obtain ⟨vs,av⟩ := (my v).mp hv
    have ne : u ≠ v := fun eq => au (eq.symm ▸ av)
    exact (t.1.2 u v ne).resolve_right fun e => fail ⟨v,u,vs,us,av,au,e⟩
  have lower := (f X Y b).1
  have upper := nx.length_le_of_subset (l₂ := List.finRange n) (fun v _ => List.mem_finRange v)
  rw [List.length_finRange] at upper
  omega

end Spanning
