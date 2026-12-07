module

public import Diamond6.Basic

@[expose] public section

namespace Diamond6

open SimpleGraph Finset
open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The edge map of an induced subgraph. -/
def inducedEdge (s : Set V) (e : (G.induce s).edgeSet) : G.edgeSet :=
  ⟨e.val.map Subtype.val, by
    obtain ⟨a,b,h,rfl⟩ := edge_surj e
    exact G.mem_edgeSet.mpr h⟩

@[simp] theorem inducedEdge_edge {s : Set V} {a b : s} (h : (G.induce s).Adj a b) :
    inducedEdge s (edge h) = edge (SimpleGraph.induce_adj.mp h) := rfl

theorem inducedEdge_injective (s : Set V) : Function.Injective (inducedEdge (G := G) s) := by
  intro e f hef
  obtain ⟨a,b,hab,rfl⟩ := edge_surj e
  obtain ⟨c,d,hcd,rfl⟩ := edge_surj f
  have h := congrArg Subtype.val hef
  change s(a.val,b.val) = s(c.val,d.val) at h
  apply Subtype.ext
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩)

theorem inducedEdge_range (s : Set V) (e : G.edgeSet) :
    (∃ f, inducedEdge s f = e) ↔ ∀ x ∈ (e : Sym2 V), x ∈ s := by
  obtain ⟨a,b,hab,rfl⟩ := edge_surj e
  constructor
  · rintro ⟨f, h⟩
    obtain ⟨c,d,hcd,rfl⟩ := edge_surj f
    rw [← h, inducedEdge_edge]
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact c.property
    · exact d.property
  · intro h
    let c : s := ⟨a, h a (Sym2.mem_iff.mpr (Or.inl rfl))⟩
    let d : s := ⟨b, h b (Sym2.mem_iff.mpr (Or.inr rfl))⟩
    exact ⟨edge (G := G.induce s) (a := c) (b := d) hab, rfl⟩

theorem sees_induced (s : Set V) (e f : (G.induce s).edgeSet) :
    Sees (G.induce s) e f ↔ Sees G (inducedEdge s e) (inducedEdge s f) := by
  obtain ⟨a,b,hab,rfl⟩ := edge_surj e
  obtain ⟨c,d,hcd,rfl⟩ := edge_surj f
  simp only [inducedEdge_edge, sees_edge, Ne, Sym2.eq_iff, Cross, induce_adj, Subtype.ext_iff]

/-- Degree bound stated pointwise, including on an empty graph. -/
def DegreeLE (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ v, G.degree v ≤ k

theorem degreeLE_induce [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (h : DegreeLE G k) (s : Set V) : DegreeLE (G.induce s) k := by
  intro v
  apply le_trans _ (h v.val)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ he => Subtype.ext he)
  intro a ha
  exact (G.mem_neighborFinset v.val a.val).mpr ((G.induce s).mem_neighborFinset v a |>.mp ha)

section Finite
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The edges to be filled in after deleting `u`. -/
noncomputable def star (G : SimpleGraph V) (u : V) : Finset G.edgeSet :=
  univ.filter fun e => u ∈ (e : Sym2 V)

@[simp] theorem mem_star {u : V} {e : G.edgeSet} :
    e ∈ star G u ↔ u ∈ (e : Sym2 V) := by simp [star]

/-- Already-coloured edges that forbid a colour on `e`. -/
noncomputable def blocked (G : SimpleGraph V) (u : V) (e : G.edgeSet) : Finset G.edgeSet :=
  univ.filter fun f => f ∉ star G u ∧ Sees G e f

@[simp] theorem mem_blocked {u : V} {e f : G.edgeSet} :
    f ∈ blocked G u e ↔ f ∉ star G u ∧ Sees G e f := by simp [blocked]

/-- The greedy test in subset form: in every nonempty subset of the star, some
edge can be coloured last. For the `i` hardest edges this is the sorted test
`b_(i) ≥ i`; the other subsets only make the test weaker. -/
def Good (G : SimpleGraph V) (u : V) : Prop :=
  ∀ S : Finset G.edgeSet, S ⊆ star G u → S.Nonempty →
    ∃ e ∈ S, (blocked G u e).card + S.card ≤ 21

/-- The conflicts already satisfied by a colouring on a finite set of edges. -/
def PartialColouring (G : SimpleGraph V) (A : Finset G.edgeSet) (c : G.edgeSet → Fin 21) : Prop :=
  ∀ e ∈ A, ∀ f ∈ A, Sees G e f → c e ≠ c f

/-- Greedily extend a colouring of the vertex deletion, without changing
any of its colours. The hardest remaining set is handled one edge at a time. See 'Extending a colouring across one vertex' in `informal-proof.md`. -/
theorem extend_at_good {u : V} (hg : Good G u) (c₀ : G.edgeSet → Fin 21)
    (hc₀ : PartialColouring G (univ \ star G u) c₀) :
    ∃ c, DColouring G c ∧ ∀ e ∉ star G u, c e = c₀ e := by
  classical
  let A := univ \ star G u
  have hA (e : G.edgeSet) : e ∈ A ↔ e ∉ star G u := by simp [A]
  have step (S : Finset G.edgeSet) : S ⊆ star G u → ∃ c,
      PartialColouring G (A ∪ S) c ∧ ∀ e ∈ A, c e = c₀ e := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hS
      by_cases hn : S.Nonempty
      · obtain ⟨e, he, hcount⟩ := hg S hS hn
        have heA : e ∉ A := fun h => (hA e).mp h (hS he)
        let T := S.erase e
        have heT : e ∉ T := notMem_erase e S
        have hTS : T ⊆ S := erase_subset _ _
        obtain ⟨c, hc, hsame⟩ := ih T (erase_ssubset he) (hTS.trans hS)
        let F := ((blocked G u e) ∪ T).image c
        have hF : F.card < (univ : Finset (Fin 21)).card := by
          have h₁ := card_image_le (s := blocked G u e ∪ T) (f := c)
          have h₂ := card_union_le (blocked G u e) T
          have h₃ : T.card + 1 = S.card := card_erase_add_one he
          have hu : (univ : Finset (Fin 21)).card = 21 := by simp
          change F.card < _
          change F.card ≤ (blocked G u e ∪ T).card at h₁
          omega
        obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hF
        have hcF (f : G.edgeSet) (hf : f ∈ A ∪ T) (hs : Sees G e f) : c f ≠ k := by
          intro heq
          apply hk
          refine mem_image.mpr ⟨f, ?_, heq⟩
          rw [mem_union] at hf ⊢
          exact hf.imp (fun h => mem_blocked.mpr ⟨(hA f).mp h, hs⟩) id
        let c' : G.edgeSet → Fin 21 := fun f => if f = e then k else c f
        have hdet (f : G.edgeSet) (hf : f ∈ A ∪ S) (hf' : f ≠ e) : f ∈ A ∪ T := by
          rw [mem_union] at hf ⊢
          exact hf.imp id (fun hs => mem_erase.mpr ⟨hf', hs⟩)
        refine ⟨c', ?_, ?_⟩
        · intro f hf g hgg hs
          by_cases hfe : f = e <;> by_cases hge : g = e
          · exact (hs.1 (hfe.trans hge.symm)).elim
          · subst f
            simpa [c', hge] using (hcF g (hdet g hgg hge) hs).symm
          · subst g
            simpa [c', hfe] using hcF f (hdet f hf hfe) (sees_symm hs)
          · simpa [c', hfe, hge] using hc f (hdet f hf hfe) g (hdet g hgg hge) hs
        · intro f hf
          have hfe : f ≠ e := fun h => heA (h ▸ hf)
          simpa [c', hfe] using hsame f hf
      · obtain rfl := not_nonempty_iff_eq_empty.mp hn
        exact ⟨c₀, by simpa [A] using hc₀, fun _ _ => rfl⟩
  obtain ⟨c, hc, hs⟩ := step (star G u) Subset.rfl
  refine ⟨c, ?_, fun e he => hs e ((hA e).mpr he)⟩
  intro e f h
  apply hc e _ f _ h <;> simp [A]

/-- Every colouring of the induced deletion of a good vertex extends to `G`. -/
theorem extend_induced {u : V} (hg : Good G u)
    (c : (G.induce {v | v ≠ u}).edgeSet → Fin 21)
    (hc : DColouring (G.induce {v | v ≠ u}) c) :
    ∃ d, DColouring G d ∧ ∀ e, d (inducedEdge {v | v ≠ u} e) = c e := by
  classical
  let s : Set V := {v | v ≠ u}
  have hsur (e : G.edgeSet) : e ∉ star G u ↔ ∃ f, inducedEdge s f = e := by
    rw [inducedEdge_range, mem_star]
    change (u ∉ (e : Sym2 V)) ↔ ∀ x ∈ (e : Sym2 V), x ≠ u
    constructor
    · rintro h x hx rfl
      exact h hx
    · exact fun h hu => h u hu rfl
  let c₀ (e : G.edgeSet) : Fin 21 := if h : e ∉ star G u then c ((hsur e).mp h).choose else 0
  have h₀ (f : (G.induce s).edgeSet) : c₀ (inducedEdge s f) = c f := by
    have hf := (hsur (inducedEdge s f)).mpr ⟨f,rfl⟩
    simp only [c₀, dite_eq_left hf]
    exact congrArg c (inducedEdge_injective s ((hsur _).mp hf).choose_spec)
  have hp : PartialColouring G (univ \ star G u) c₀ := by
    intro e he f hf h
    obtain ⟨e', rfl⟩ := (hsur e).mp (mem_sdiff.mp he).2
    obtain ⟨f', rfl⟩ := (hsur f).mp (mem_sdiff.mp hf).2
    rw [h₀, h₀]
    exact hc e' f' ((sees_induced s e' f').mpr h)
  obtain ⟨d, hd, hs⟩ := extend_at_good hg c₀ hp
  refine ⟨d, hd, fun e => ?_⟩
  exact (hs _ ((hsur _).mpr ⟨e,rfl⟩)).trans (h₀ e)

end Finite
end Diamond6
