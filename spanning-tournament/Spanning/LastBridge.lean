module

public import Spanning.Triangle

@[expose] public section
namespace Spanning

/-- Delete a and the only possible separator predecessor of w. A surviving arc
into the rest of X cannot start at x or on the opposite side of the cut.
Its tail is therefore a separator vertex beaten by w. -/
theorem last_bridge {n : Nat} {T : Digraph n} {s : List (Fin n)}
    {X : Fin n → Prop} {x a w : Fin n}
    (t : Tournament T) (hs : s.length = 3) (cut : Sep T s X)
    (hx : x ∉ s) (_xx : X x) (ha : a ∉ s) (_xa : X a) (win : T x a)
    (only : ∀ u, u ∉ s → X u → T x u → u = a)
    (hw : w ∉ s) (one : ∀ i ∈ s, ∀ j ∈ s, T i w → T j w → i = j)
    (extra : ∃ u, u ∉ s ∧ X u ∧ u ≠ x ∧ u ≠ a)
    (minimal : ∀ r : List (Fin n), r.Nodup → r.length < 3 → Crosses T r) :
    ∃ z ∈ s, ∃ u, u ∉ s ∧ X u ∧ u ≠ x ∧ u ≠ a ∧ T w z ∧ T z u := by
  have pick : ∃ i ∈ s, ∀ z ∈ s, T z w → z = i := by
    by_cases existsIn : ∃ i ∈ s, T i w
    · obtain ⟨i,hi,e⟩ := existsIn
      exact ⟨i,hi,fun z hz f => one z hz i hi f e⟩
    · have nonempty : ∃ i, i ∈ s := by
        cases s with
        | nil => simp at hs
        | cons i l => exact ⟨i,by simp⟩
      obtain ⟨i,hi⟩ := nonempty
      exact ⟨i,hi,fun z hz f => False.elim (existsIn ⟨z,hz,f⟩)⟩
  obtain ⟨i,hi,unique⟩ := pick
  have ai : a ≠ i := fun e => ha (e.symm ▸ hi)
  have xi : x ≠ i := fun e => hx (e.symm ▸ hi)
  have xne : x ≠ a := fun e => t.1.1 a (e ▸ win)
  obtain ⟨v,hv,xv,vx,va⟩ := extra
  have vi : v ≠ i := fun e => hv (e.symm ▸ hi)
  let B := fun p => p ∉ s ∧ X p ∧ p ≠ x ∧ p ≠ a
  have bx : ¬ B x := fun h => h.2.2.1 rfl
  have bv : B v := ⟨hv,xv,vx,va⟩
  obtain ⟨z,u,hz,_,bz,nbu,e⟩ :=
    minimal [a,i] (by simp [ai]) (by simp) (fun p => ¬ B p) x v
      (by simp [xne,xi]) (by simp [va,vi]) bx (fun f => f bv)
  obtain ⟨hu,xu,ux,ua⟩ : B u := Classical.byContradiction nbu
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hz
  have zs : z ∈ s := by
    apply Classical.byContradiction
    intro out
    have xz : X z := Classical.byContradiction fun nz =>
      t.2 z u e (cut u z hu out xu nz)
    have zx : z ≠ x := fun eq => ua (only u hu xu (eq ▸ e))
    exact bz ⟨out,xz,zx,hz.1⟩
  have wz : w ≠ z := fun eq => hw (eq.symm ▸ zs)
  exact ⟨z,zs,u,hu,xu,ux,ua,(t.1.2 w z wz).resolve_right (fun f => hz.2 (unique z zs f)),e⟩

end Spanning
