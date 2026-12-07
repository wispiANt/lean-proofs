module

public import Diamond6.Propagation

@[expose] public section

namespace Diamond6

open SimpleGraph
open scoped Classical

universe u v
variable {V : Type u} {G : SimpleGraph V}

/-- Pull a colouring back along an induced embedding. -/
theorem pull_colouring {W : Type v} {H : SimpleGraph W} (f : V ↪ W)
    (hf : ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b)) (c : H.edgeSet → Fin 21) (hc : DColouring H c) :
    ∃ d : G.edgeSet → Fin 21, DColouring G d := by
  let m (e : G.edgeSet) : H.edgeSet := ⟨e.val.map f, by
    obtain ⟨a,b,h,rfl⟩ := edge_surj e
    exact H.mem_edgeSet.mpr ((hf a b).mp h)⟩
  refine ⟨c ∘ m, ?_⟩
  intro e g hs
  obtain ⟨a,b,hab,rfl⟩ := edge_surj e
  obtain ⟨x,y,hxy,rfl⟩ := edge_surj g
  apply hc
  change Sees H (edge ((hf a b).mp hab)) (edge ((hf x y).mp hxy))
  rw [sees_edge, Ne, Sym2.eq_iff] at hs ⊢
  simpa only [Ne, Sym2.eq_iff, f.injective.eq_iff, Cross, ← hf] using hs

/-- An induced colouring on an edge-closed set and one on its complement can
share the same palette, since there are no conflicts between the sides. -/
theorem glue_colouring (s : Set V) (hs : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s)
    (a : (G.induce s).edgeSet → Fin 21) (ha : DColouring (G.induce s) a)
    (b : (G.induce sᶜ).edgeSet → Fin 21) (hb : DColouring (G.induce sᶜ) b) :
    ∃ c : G.edgeSet → Fin 21, DColouring G c := by
  let inside (e : G.edgeSet) := ∃ f, inducedEdge s f = e
  have outside (e : G.edgeSet) (h : ¬inside e) : ∃ f, inducedEdge sᶜ f = e := by
    obtain ⟨x,y,hxy,rfl⟩ := edge_surj e
    apply (inducedEdge_range sᶜ _).mpr
    have hnone : x ∉ s ∧ y ∉ s := by
      constructor
      · intro hx
        apply h
        exact (inducedEdge_range s _).mpr (by
          intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact hx
          · exact hs _ hx _ hxy)
      · intro hy
        apply h
        exact (inducedEdge_range s _).mpr (by
          intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact hs _ hy _ hxy.symm
          · exact hy)
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hnone.1
    · exact hnone.2
  let c (e : G.edgeSet) : Fin 21 := if h : inside e then a h.choose else b (outside e h).choose
  have cross_side (e f : G.edgeSet) (he : inside e) (hf : ¬inside f) (hc : Sees G e f) : False := by
    obtain ⟨x,y,hxy,rfl⟩ := edge_surj e
    obtain ⟨z,w,hzw,rfl⟩ := edge_surj f
    have hIn := (inducedEdge_range s _).mp he
    have hOut := (inducedEdge_range sᶜ _).mp (outside _ hf)
    have hx := hIn x (Sym2.mem_iff.mpr (Or.inl rfl))
    have hy := hIn y (Sym2.mem_iff.mpr (Or.inr rfl))
    have hz : z ∉ s := hOut z (Sym2.mem_iff.mpr (Or.inl rfl))
    have hw : w ∉ s := hOut w (Sym2.mem_iff.mpr (Or.inr rfl))
    have nu : ¬G.Adj x z := fun h => hz (hs _ hx _ h)
    have nv : ¬G.Adj x w := fun h => hw (hs _ hx _ h)
    have ⟨_, h⟩ := (sees_edge hxy hzw).mp hc
    rcases h with h | h | h | h | h
    · exact hz (h ▸ hx)
    · exact hw (h ▸ hx)
    · exact hz (h ▸ hy)
    · exact hw (h ▸ hy)
    · unfold Cross at h
      tauto
  refine ⟨c, ?_⟩
  intro e f h
  by_cases he : inside e <;> by_cases hf : inside f
  · simp only [c, dite_eq_left he, dite_eq_left hf]
    apply ha
    apply (sees_induced s _ _).mpr
    simpa only [he.choose_spec, hf.choose_spec] using h
  · exact (cross_side e f he hf h).elim
  · exact (cross_side f e hf he (sees_symm h)).elim
  · simp only [c, dite_eq_right he, dite_eq_right hf]
    apply hb
    apply (sees_induced sᶜ _ _).mpr
    simpa only [(outside e he).choose_spec,(outside f hf).choose_spec] using h

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private theorem colour_from_copy {W : Type v} {H : SimpleGraph W} [Nonempty W]
    (K : ClosedCopy H G) (col : H.edgeSet → Fin 21) (hcol : DColouring H col)
    (ih : ∀ s : Set V, s.Nonempty → ∃ c : (G.induce sᶜ).edgeSet → Fin 21,
      DColouring (G.induce sᶜ) c) : ∃ c, DColouring G c := by
  let s := Set.range K.vertex
  have hc : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s := by
    rintro x ⟨i,rfl⟩ y hy
    exact K.closed i y hy
  let incl : W ≃ s := Equiv.ofInjective K.vertex K.vertex.injective
  obtain ⟨a, ha⟩ := pull_colouring (G := G.induce s) incl.symm.toEmbedding (fun x y => by
    rw [← K.adj_iff]
    change G.Adj x.val y.val ↔ G.Adj ((incl (incl.symm x)).val) ((incl (incl.symm y)).val)
    simp) col hcol
  obtain ⟨i⟩ := ‹Nonempty W›
  obtain ⟨b, hb⟩ := ih s ⟨K.vertex i,⟨i,rfl⟩⟩
  exact glue_colouring s hc a ha b hb

/-- Strong induction on the number of vertices, using an induced deletion at
a good root or an entire closed multipartite component otherwise. -/
theorem colour_degree_six (checkMasks : MaskTableChecked) (hd : DegreeLE G 6) : ∃ c, DColouring G c := by
  classical
  suffices h : ∀ n : ℕ, ∀ (A : Type u) [Fintype A] [DecidableEq A]
      (H : SimpleGraph A) [DecidableRel H.Adj], Fintype.card A = n → DegreeLE H 6 → ∃ c, DColouring H c by
    exact h (Fintype.card V) V G rfl hd
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A _ _ H _ hA hH
    have smaller (s : Set A) (x : A) (hx : x ∉ s) : ∃ c, DColouring (H.induce s) c := by
      have hh : Fintype.card s < Fintype.card A := Fintype.card_subtype_lt hx
      exact ih (Fintype.card s) (hA ▸ hh) s (H.induce s) rfl (degreeLE_induce hH s)
    by_cases hg : ∃ u, Good H u
    · obtain ⟨u,hu⟩ := hg
      obtain ⟨c,hc⟩ := smaller {v | v ≠ u} u (by simp)
      obtain ⟨d,hD,_⟩ := extend_induced hu c hc
      exact ⟨d,hD⟩
    · by_cases ha : Nonempty A
      · obtain ⟨u⟩ := ha
        have hbad : ∀ u, ¬Good H u := fun u hu => hg ⟨u,hu⟩
        have hm (s : Set A) (hs : s.Nonempty) : ∃ c, DColouring (H.induce sᶜ) c := by
          obtain ⟨x,hx⟩ := hs
          exact smaller sᶜ x (by simpa using hx)
        rcases closed_copy_of_bad checkMasks hH hbad u with hcopy | hcopy
        · obtain ⟨K⟩ := hcopy
          exact colour_from_copy K partiteColour colour2222 hm
        · obtain ⟨K⟩ := hcopy
          exact colour_from_copy K partiteColour colour333 hm
      · refine ⟨fun _ => 0, ?_⟩
        intro e
        obtain ⟨u,_,_,_⟩ := edge_surj e
        exact (ha ⟨u⟩).elim

end Diamond6
