module

public import Spanning.Basic

@[expose] public section
namespace Spanning
variable {n : Nat} {D : Digraph n} {s : List (Fin n)}

/-- Every surviving nontrivial cut has an outgoing arc. -/
def Crosses (D : Digraph n) (s : List (Fin n)) : Prop :=
  ∀ A : Fin n → Prop, ∀ x y, x ∉ s → y ∉ s → A x → ¬ A y →
    ∃ u v, u ∉ s ∧ v ∉ s ∧ A u ∧ ¬ A v ∧ D u v

theorem Reach.alive {x y} (p : Reach D s x y) : y ∉ s := by
  cases p with
  | refl h => exact h
  | step _ _ h => exact h

theorem crosses_iff : Crosses D s ↔ ∀ x y, x ∉ s → y ∉ s → Reach D s x y := by
  constructor
  · intro h x y hx hy
    apply Classical.byContradiction
    intro hxy
    obtain ⟨u,v,_,hv,hu,hv',e⟩ := h (Reach D s x) x y hx hy (.refl hx) hxy
    exact hv' (.step hu e hv)
  · intro h A x y hx hy ax ay
    apply Classical.byContradiction
    intro bad
    apply ay
    have closed : ∀ z, Reach D s x z → A z := by
      intro z p
      induction p with
      | refl => exact ax
      | @step u v p e hv ih =>
        apply Classical.byContradiction
        intro av
        exact bad ⟨u,v,p.alive,hv,ih,av,e⟩
    exact closed y (h x y hx hy)

theorem strong_iff_cuts {k : Nat} : Strong D k ↔
    k < n ∧ ∀ s : List (Fin n), s.Nodup → s.length < k → Crosses D s := by
  simp only [Strong, crosses_iff]

theorem strong_one : Strong D 1 ↔ 1 < n ∧ Crosses D [] := by
  rw [strong_iff_cuts]
  constructor
  · exact fun h => ⟨h.1,h.2 [] .nil (by simp)⟩
  · rintro ⟨hn,h⟩
    refine ⟨hn, ?_⟩
    intro s _ hl
    cases s
    · exact h
    · simp at hl

end Spanning
