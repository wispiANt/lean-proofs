module

public import Spanning.Flip

@[expose] public section
namespace Spanning

variable {n : Nat} {T D G : Digraph n} {x y z : Fin n} {s : List (Fin n)}

/-- A path avoiding `s`. The prefix of each step also avoids its new endpoint. -/
inductive SimplePath (G : Digraph n) (x : Fin n) : List (Fin n) → Fin n → Prop
  | refl {s : List (Fin n)} (hx : x ∉ s) : SimplePath G x s x
  | step {s : List (Fin n)} {y z : Fin n} (prefixPath : SimplePath G x (z :: s) y) (e : G y z) (hz : z ∉ s) :
      SimplePath G x s z

theorem SimplePath.weaken (p : SimplePath G x s y) {r : List (Fin n)} (h : r ⊆ s) :
    SimplePath G x r y := by
  induction p generalizing r with
  | refl hx => exact .refl (fun hr => hx (h hr))
  | step _ e hz ih => exact .step (ih (List.cons_subset_cons _ h)) e (fun hr => hz (h hr))

/-- Either the path also avoids `z`, or a prefix ends at `z`. -/
theorem SimplePath.avoid_or_hit (p : SimplePath G x s y) (z : Fin n) :
    SimplePath G x (s ++ [z]) y ∨ SimplePath G x s z := by
  induction p with
  | refl hx =>
    by_cases eq : x = z
    · subst z
      exact .inr (.refl hx)
    · exact .inl (.refl (by simp [hx, eq]))
  | @step s u v q e hv ih =>
    by_cases eq : v = z
    · subst z
      exact .inr (.step q e hv)
    · rcases ih with a | b
      · exact .inl (.step a e (by simp [hv, eq]))
      · exact .inr (b.weaken (by intro i hi; simp [hi]))

theorem Reach.simplePath (p : Reach G s x y) : SimplePath G x s y := by
  induction p with
  | refl hx => exact .refl hx
  | @step u v _ e hv ih =>
    rcases ih.avoid_or_hit v with a | b
    · exact .step (a.weaken (by intro i h; simp at h ⊢; grind)) e hv
    · exact b

theorem Transfer.trans_endpoint {U V : Digraph n} (a : Transfer T U x y)
    (b : Transfer U V y z) (ne : x ≠ z) : Transfer T V x z := by
  obtain ⟨xy, ax, ay, rest⟩ := a
  obtain ⟨yz, by', bz, rest'⟩ := b
  refine ⟨ne, ?_, ?_, ?_⟩
  · rw [rest' x xy ne, ax]
  · rw [bz, rest z (Ne.symm ne) (Ne.symm yz)]
  · intro w wx wz
    by_cases eq : w = y
    · subst w
      exact by'.trans ay
    · rw [rest' w eq wz, rest w wx eq]

theorem SimplePath.alive (p : SimplePath G x s y) : y ∉ s := by
  cases p with
  | refl hx => exact hx
  | step _ _ hy => exact hy

/-- Reverse the prefix before flipping the final arc. Keeping all arcs incident
to avoided vertices ensures that this last arc is still available. -/
theorem SimplePath.reverse (t : Tournament T) (sub : Subgraph T D)
    (p : SimplePath (Flex T D) x s y) (ne : x ≠ y) :
    ∃ U, Tournament U ∧ Subgraph U D ∧ Transfer T U x y ∧
      ∀ a b, a ∈ s ∨ b ∈ s → (U a b ↔ T a b) := by
  induction p with
  | refl => exact False.elim (ne rfl)
  | @step s u v q e hv ih =>
    have hu : u ∉ s := fun h => q.alive (by simp [h])
    have away (a b) (h : a ∈ s ∨ b ∈ s) :
        (a ≠ u ∧ a ≠ v) ∨ (b ≠ u ∧ b ≠ v) := by grind
    by_cases xu : x = u
    · subst u
      obtain ⟨U,tU,sU,tr,fix⟩ := flip_step t sub e
      exact ⟨U,tU,sU,tr,fun a b h => fix a b (away a b h)⟩
    · obtain ⟨U,tU,sU,tr,fix⟩ := ih xu
      have arc : Flex U D u v := ⟨(fix u v (.inr (by simp))).mpr e.1, e.2⟩
      obtain ⟨V,tV,sV,tr',fix'⟩ := flip_step tU sU arc
      refine ⟨V,tV,sV,tr.trans_endpoint tr' ne,?_⟩
      intro a b h
      exact (fix' a b (away a b h)).trans (fix a b (by simp; grind))

theorem reverse_path (t : Tournament T) (sub : Subgraph T D)
    (p : Reach (Flex T D) [] x y) (ne : x ≠ y) :
    ∃ U, Tournament U ∧ Subgraph U D ∧ Transfer T U x y := by
  obtain ⟨U,tU,sU,tr,_⟩ := p.simplePath.reverse t sub ne
  exact ⟨U,tU,sU,tr⟩

end Spanning
