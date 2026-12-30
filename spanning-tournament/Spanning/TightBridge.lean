module

public import Spanning.Triangle

@[expose] public section
namespace Spanning

/-- Delete x's internal outneighbors and w's incoming separator neighbors.
An arc entering the remaining source side away from x must start at a
separator vertex beaten by w. -/
theorem tight_bridge {n : Nat} {T : Digraph n} {s P Z : List (Fin n)}
    {X : Fin n → Prop} {x w : Fin n}
    (t : Tournament T) (cut : Sep T s X) (hx : x ∉ s) (_xx : X x)
    (hw : w ∉ s) (_nw : ¬ X w)
    (np : P.Nodup) (wins : ∀ a, a ∈ P ↔ a ∉ s ∧ X a ∧ T x a)
    (nz : Z.Nodup) (loss : ∀ z, z ∈ Z ↔ z ∈ s ∧ T z w)
    (size : P.length + Z.length ≤ s.length) (extra : ∃ u, u ∉ s ∧ X u ∧ T u x)
    (minimal : ∀ r : List (Fin n), r.Nodup → r.length ≤ s.length → ∀ A : Fin n → Prop,
      (∀ v, v ∉ r → A v → v ∉ s ∧ X v ∧ v ≠ x) →
      (∃ v, v ∉ r ∧ A v) → x ∉ r → Sep T r A → False) :
    ∃ z ∈ s, ∃ u, u ∉ s ∧ X u ∧ u ≠ x ∧ u ∉ P ∧ T w z ∧ T z u := by
  have nd : (P ++ Z).Nodup := by
    refine List.nodup_append.mpr ⟨np,nz,?_⟩
    intro a ha b hb e
    subst b
    exact ((wins a).mp ha).1 ((loss a).mp hb).1
  have sz : (P ++ Z).length ≤ s.length := by rwa [List.length_append]
  obtain ⟨a,ha,xa,ax⟩ := extra
  have live (i) (hi : i ∉ s) (no : ¬ T x i) : i ∉ P ++ Z := by
    intro mem
    rcases List.mem_append.mp mem with p|z
    · exact no ((wins i).mp p).2.2
    · exact hi ((loss i).mp z).1
  let B := fun p => p ∉ s ∧ X p ∧ p ≠ x
  have ba : B a := ⟨ha,xa,fun e => t.1.1 x (e ▸ ax)⟩
  apply Classical.byContradiction
  intro no
  apply minimal (P ++ Z) nd sz B (fun _ _ b => b)
    ⟨a,live a ha (t.2 a x ax),ba⟩ (live x hx (t.1.1 x))
  intro u z hu hz bu bz
  have ne : u ≠ z := fun e => bz (e ▸ bu)
  apply (t.1.2 u z ne).resolve_right
  intro e
  obtain ⟨us,xu,ux⟩ := bu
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
  exact no ⟨z,zs,u,us,xu,ux,up,arc,e⟩

end Spanning
