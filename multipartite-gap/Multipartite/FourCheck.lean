module
public import Multipartite.Words
@[expose] public section
namespace Gap.Four.Check
open Finset
open scoped Classical

/-- A finite set of projected words. A test names a proposed cover, and
`avoids` identifies words escaping it. Compatibility need only be necessary. -/
structure Pool (P T : Type) where
  avoids : T → P → Bool
  compat : P → P → Bool
  tests : List T

variable {P T : Type} (A : Pool P T)

/-- Recursive refutation by branching on an escaping projected word. -/
def blocked : ℕ → List P → Bool
  | 0, ps => A.tests.any fun t => ps.all fun p => !(A.avoids t p)
  | n+1, ps => A.tests.any fun t => ps.all fun p =>
      !(A.avoids t p) || blocked n (ps.filter (A.compat p))

variable {k b : ℕ} (G : Graph k 4)

/-- A realization in a graph. A star at an unseen letter may be treated
as a possible agreement, provided the compatibility implication holds. -/
structure Realizes (proj : G.V → P) (labels : T → Finset (Fin 4 × G.V)) (budget : ℕ) : Prop where
  size : ∀ t ∈ A.tests, (labels t).card ≤ budget
  miss : ∀ t ∈ A.tests, ∀ x, ¬(labels t ∩ G.word x).Nonempty → A.avoids t (proj x)
  compatible : ∀ x y, A.compat (proj x) (proj y)

theorem sound {proj : G.V → P} {labels : T → Finset (Fin 4 × G.V)}
    (h : Realizes A G proj labels b) (n : ℕ) (ps : List P)
    (inside : ∀ x, proj x ∈ ps) (check : blocked A n ps = true) : G.cost ≤ b := by
  by_contra! bad
  have escape (t : T) (ht : t ∈ A.tests) : ∃ x, A.avoids t (proj x) := by
    by_contra! H
    exact bad.not_ge ((G.hit (S := labels t) (fun x => by
      by_contra hx
      exact H x (h.miss t ht x hx))).trans (h.size t ht))
  induction n generalizing ps with
  | zero =>
    obtain ⟨t,ht,e⟩ := List.any_eq_true.mp check
    obtain ⟨x,hx⟩ := escape t ht
    have := List.all_eq_true.mp e _ (inside x)
    simp [hx] at this
  | succ n ih =>
    obtain ⟨t,ht,e⟩ := List.any_eq_true.mp check
    obtain ⟨x,hx⟩ := escape t ht
    have step := List.all_eq_true.mp e _ (inside x)
    simp only [hx,Bool.not_true,Bool.false_or] at step
    exact ih _ (fun y => List.mem_filter.mpr ⟨inside y,h.compatible x y⟩) step

/-- A counterexample admits a disjoint mate in its own part, even if
we require that the mate avoid an additional set of labels. -/
theorem mate (bad : b < G.cost) (x : G.V) (S : Finset (Fin 4 × G.V))
    (hs : 4 + S.card ≤ b) :
    ∃ y, G.part x = G.part y ∧ ¬((G.word x ∪ S) ∩ G.word y).Nonempty := by
  by_contra! h
  apply bad.not_ge
  apply le_trans (G.hit (S := G.word x ∪ S) _)
  · apply (card_union_le _ _).trans
    rwa [G.size]
  intro y
  by_cases e : G.part x = G.part y
  · exact h y e
  obtain ⟨p,hp⟩ := G.meet e
  exact ⟨p,inter_subset_inter subset_union_left (Subset.refl _) hp⟩


/-- Discharge the exceptional case in which every disjoint mate has
the same word. One extra label suffices to cover every such mate. -/
theorem unique_mate (x : G.V)
    (uniq : ∀ y z, G.part x = G.part y → G.part x = G.part z →
      ¬(G.word x ∩ G.word y).Nonempty → ¬(G.word x ∩ G.word z).Nonempty →
      G.word y = G.word z) : G.cost ≤ 5 := by
  by_contra! h
  obtain ⟨y,hy,e⟩ := mate G h x ∅ (by simp)
  rw [union_empty] at e
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (G.word y).card by rw [G.size]; decide)
  obtain ⟨z,hz,f⟩ := mate G h x {p} (by simp)
  have n : ¬(G.word x ∩ G.word z).Nonempty := by
    rintro ⟨q,hq⟩
    exact f ⟨q,inter_subset_inter subset_union_left (Subset.refl _) hq⟩
  exact f ⟨p,mem_inter.mpr ⟨mem_union_right _ (mem_singleton_self _),
    (uniq y z hy hz e n) ▸ hp⟩⟩

end Gap.Four.Check
