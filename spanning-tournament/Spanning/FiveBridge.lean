module

public import Spanning.Triangle

@[expose] public section
namespace Spanning

/-- Delete x's internal outneighbors and w's incoming separator neighbors.
An arc entering the remaining source side away from x must start at a
separator vertex beaten by w. -/
theorem five_bridge {n : Nat} {T : Digraph n} {s P Z : List (Fin n)}
    {X : Fin n → Prop} {x w : Fin n}
    (t : Tournament T) (cut : Sep T s X) (hx : x ∉ s) (_xx : X x)
    (hw : w ∉ s) (_nw : ¬ X w)
    (np : P.Nodup) (wins : ∀ a, a ∈ P ↔ a ∉ s ∧ X a ∧ T x a)
    (nz : Z.Nodup) (loss : ∀ z, z ∈ Z ↔ z ∈ s ∧ T z w)
    (size : P.length + Z.length < 4) (extra : ∃ u, u ∉ s ∧ X u ∧ T u x)
    (minimal : ∀ r : List (Fin n), r.Nodup → r.length < 4 → Crosses T r) :
    ∃ z ∈ s, ∃ u, u ∉ s ∧ X u ∧ u ≠ x ∧ u ∉ P ∧ T w z ∧ T z u := by
  have nd : (P ++ Z).Nodup := by
    refine List.nodup_append.mpr ⟨np,nz,?_⟩
    intro a ha b hb e
    subst b
    exact ((wins a).mp ha).1 ((loss a).mp hb).1
  have sz : (P ++ Z).length < 4 := by rwa [List.length_append]
  obtain ⟨a,ha,xa,ax⟩ := extra
  have live (i) (hi : i ∉ s) (no : ¬ T x i) : i ∉ P ++ Z := by
    intro mem
    rcases List.mem_append.mp mem with p|z
    · exact no ((wins i).mp p).2.2
    · exact hi ((loss i).mp z).1
  let B := fun p => p ∉ s ∧ X p ∧ p ≠ x
  have bx : ¬ B x := fun h => h.2.2 rfl
  have ba : B a := ⟨ha,xa,fun e => t.1.1 x (e ▸ ax)⟩
  obtain ⟨z,u,hz,hu,bz,nbu,e⟩ := minimal (P ++ Z) nd sz (fun p => ¬ B p) x a
    (live x hx (t.1.1 x)) (live a ha (t.2 a x ax)) bx (fun f => f ba)
  obtain ⟨us,xu,ux⟩ : B u := Classical.byContradiction nbu
  have up : u ∉ P := fun mem => hu (List.mem_append.mpr (.inl mem))
  have zs : z ∈ s := by
    apply Classical.byContradiction
    intro out
    have xz : X z := Classical.byContradiction fun nz =>
      t.2 z u e (cut u z us out xu nz)
    have zx : z ≠ x := fun eq => up ((wins u).mpr ⟨us,xu,eq ▸ e⟩)
    exact bz ⟨out,xz,zx⟩
  have wz : w ≠ z := fun eq => hw (eq.symm ▸ zs)
  have arc := (t.1.2 w z wz).resolve_right fun zw =>
    hz (List.mem_append.mpr (.inr ((loss z).mpr ⟨zs,zw⟩)))
  exact ⟨z,zs,u,us,xu,ux,up,arc,e⟩

end Spanning
