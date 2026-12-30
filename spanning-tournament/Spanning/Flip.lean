module

public import Spanning.Degree

@[expose] public section
namespace Spanning
variable {n : Nat} {T D : Digraph n} {x y : Fin n}

private theorem sum_gain (f g : Fin n → Nat) (a : Fin n)
    (ha : f a = g a + 1) (he : ∀ b, b ≠ a → f b = g b)
    (l : List (Fin n)) (nd : l.Nodup) (mem : a ∈ l) :
    (l.map f).sum = (l.map g).sum + 1 := by
  induction l with
  | nil => simp at mem
  | cons b l ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    by_cases e : b = a
    · subst b
      rw [List.map_congr_left (l := l) (f := f) (g := g)
        (fun c hc => he c (fun eq => out (eq ▸ hc))), ha]
      omega
    · rw [he b e, ih nd' ((List.mem_cons.mp mem).resolve_left (Ne.symm e))]
      omega

def flip (T : Digraph n) (x y : Fin n) : Digraph n :=
  fun a b => (a = y ∧ b = x) ∨ (T a b ∧ ¬ (a = x ∧ b = y))

theorem flip_spec (t : Tournament T) (sub : Subgraph T D) (e : Flex T D x y) :
    let U := flip T x y
    Tournament U ∧ Subgraph U D ∧ Transfer T U x y ∧
      ∀ a b, (a ≠ x ∧ a ≠ y) ∨ (b ≠ x ∧ b ≠ y) → (U a b ↔ T a b) := by
  classical
  obtain ⟨xy,yx⟩ := e
  obtain ⟨⟨loops,pairs⟩,asymm⟩ := t
  have ne : x ≠ y := by grind
  have no := asymm x y xy
  refine ⟨⟨⟨?_,?_⟩,?_⟩, ?_, ⟨ne,?_,?_,?_⟩, ?_⟩
  · unfold flip; grind
  · intro a b ab
    have := pairs a b ab
    unfold flip; grind
  · unfold flip; grind
  · unfold Subgraph flip
    unfold Subgraph at sub
    grind
  · unfold indeg
    apply sum_gain _ _ y _ _ _ (List.nodup_finRange n) (List.mem_finRange y)
    · simp [flip, no]
    · intro b hb
      simp [flip,hb,ne]
  · symm
    unfold indeg
    apply sum_gain _ _ x _ _ _ (List.nodup_finRange n) (List.mem_finRange x)
    · simp [flip, xy, ne]
    · intro b hb
      simp [flip,hb,Ne.symm ne]
  · intro z zx zy
    simp [indeg, flip,zx,zy]
  · unfold flip; grind

theorem flip_step (t : Tournament T) (sub : Subgraph T D) (e : Flex T D x y) :
    ∃ U, Tournament U ∧ Subgraph U D ∧ Transfer T U x y ∧
      ∀ a b, (a ≠ x ∧ a ≠ y) ∨ (b ≠ x ∧ b ≠ y) → (U a b ↔ T a b) :=
  ⟨_,flip_spec t sub e⟩

end Spanning
