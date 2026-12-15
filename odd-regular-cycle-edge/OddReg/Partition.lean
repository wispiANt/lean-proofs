module

public import Mathlib
public import OddReg.Growth
public import OddReg.Orientation

@[expose] public section

/-!
# Assemble a genuine edge partition of a `(2k+1)`-regular graph

Given an all-odd edge set `J` (`boundary J = univ`) inside `G`, the complement `E \ J` has even
degree `2k + 1 - inc J x ≤ 2k` everywhere. `parts_of_even` splits it into `k` colours, each
meeting every vertex in `0` or `2` edges. Discarding empty colours and adding one singleton per
edge of `J` gives a partition of `E` into at most `|J| + k` nonempty parts, each a single edge or
a (possibly disconnected) 2-regular edge set. Incidence and boundary are `inc`, `boundary`.
-/

namespace OddReg

open Finset

/-- `inc` of the edge set is the degree (`nbr_card` with constant `True`). -/
theorem inc_edgeFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : inc G.edgeFinset x = G.degree x := by
  have h := nbr_card G.edgeFinset x (fun _ => True)
  have e1 : (univ.filter fun y => s(x, y) ∈ G.edgeFinset ∧ True) = G.neighborFinset x := by
    ext y
    simp
  have e2 : (G.edgeFinset.filter fun e => x ∈ e ∧ True) = G.edgeFinset.filter fun e => x ∈ e := by
    ext e
    simp
  have c1 := congrArg card e1
  have c2 := congrArg card e2
  rw [G.card_neighborFinset_eq_degree] at c1
  unfold inc
  omega

/-- Incidence is additive over `J ⊆ E` and `E \ J`. -/
theorem inc_sdiff {V : Type*} [Fintype V] [DecidableEq V] (J E : Finset (Sym2 V)) (hJE : J ⊆ E)
    (x : V) : inc J x + inc (E \ J) x = inc E x := by
  unfold inc
  have hs := card_filter_add_card_filter_not (s := E.filter fun e => x ∈ e) (fun e => e ∈ J)
  rw [filter_filter, filter_filter] at hs
  have h1 : (E.filter fun e => x ∈ e ∧ e ∈ J) = J.filter fun e => x ∈ e := by
    ext e
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hJE h.1, h.2, h.1⟩⟩
  have h2 : (E.filter fun e => x ∈ e ∧ ¬ e ∈ J) = (E \ J).filter fun e => x ∈ e := by
    ext e
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  have c1 := congrArg card h1
  have c2 := congrArg card h2
  omega

/-- The checked complement split: removing an all-odd `J ⊆ E` from a `(2k+1)`-regular graph
leaves a loopless edge set with even degrees `≤ 2k` (the hypotheses of `parts_of_even`). -/
theorem compl_split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hdeg : ∀ x, G.degree x = 2 * k + 1) (J : Finset (Sym2 V))
    (hJE : J ⊆ G.edgeFinset) (hbd : boundary J = univ) :
    (∀ x, s(x, x) ∉ G.edgeFinset \ J) ∧
      ∀ x, Even (inc (G.edgeFinset \ J) x) ∧ inc (G.edgeFinset \ J) x ≤ 2 * k := by
  refine ⟨fun x h => ?_, fun x => ?_⟩
  · have := (mem_sdiff.1 h).1
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
    exact G.irrefl this
  · have hx : x ∈ boundary J := by
      rw [hbd]
      exact mem_univ x
    unfold boundary at hx
    obtain ⟨m, hm⟩ := (mem_filter.1 hx).2
    have hsplit := inc_sdiff J G.edgeFinset hJE x
    have hE := inc_edgeFinset G x
    rw [hdeg x] at hE
    exact ⟨⟨k - m, by omega⟩, by omega⟩

/-- Graph-free assembly: drop empty colours of a `k`-colouring of `E \ J` and add singletons of
`J`. Colours may be disconnected; empty colours are allowed. -/
theorem assemble {V : Type*} [Fintype V] [DecidableEq V] (E J : Finset (Sym2 V)) (k : ℕ)
    (hJE : J ⊆ E) (P : Fin k → Finset (Sym2 V))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j)) (hcov : univ.biUnion P = E \ J)
    (hpart : ∀ i x, inc (P i) x = 0 ∨ inc (P i) x = 2) :
    ∃ Q : Finset (Finset (Sym2 V)), Q.card ≤ J.card + k ∧
      (Q : Set (Finset (Sym2 V))).Pairwise Disjoint ∧ Q.biUnion id = E ∧
      ∀ S ∈ Q, S.Nonempty ∧ (S.card = 1 ∨ ∀ x, inc S x = 0 ∨ inc S x = 2) := by
  have hPR : ∀ i, P i ⊆ E \ J := fun i e he => by
    rw [← hcov]
    exact mem_biUnion.2 ⟨i, mem_univ i, he⟩
  refine ⟨(univ.image P).filter (fun S => S.Nonempty) ∪ J.image (fun e => ({e} : Finset (Sym2 V))),
    ?_, ?_, ?_, ?_⟩
  · have h1 := card_union_le ((univ.image P).filter (fun S => S.Nonempty))
      (J.image (fun e => ({e} : Finset (Sym2 V))))
    have h2 := card_filter_le (univ.image P) (fun S => S.Nonempty)
    have h3 := card_image_le (s := (univ : Finset (Fin k))) (f := P)
    rw [card_univ, Fintype.card_fin] at h3
    have h4 := card_image_le (s := J) (f := fun e => ({e} : Finset (Sym2 V)))
    omega
  · intro S hS T hT hST
    rw [mem_coe] at hS hT
    simp only [mem_union, mem_filter, mem_image, mem_univ, true_and] at hS hT
    rcases hS with ⟨⟨i, rfl⟩, -⟩ | ⟨e, he, rfl⟩ <;> rcases hT with ⟨⟨j, rfl⟩, -⟩ | ⟨f, hf, rfl⟩
    · exact hdisj fun hij => hST (congrArg P hij)
    · rw [disjoint_singleton_right]
      exact fun h => (mem_sdiff.1 (hPR i h)).2 hf
    · rw [disjoint_singleton_left]
      exact fun h => (mem_sdiff.1 (hPR j h)).2 he
    · rw [disjoint_singleton]
      exact fun h => hST (by rw [h])
  · ext e
    simp only [mem_biUnion, mem_union, mem_filter, mem_image, mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨S, ⟨⟨i, rfl⟩, -⟩ | ⟨f, hf, rfl⟩, he⟩
      · exact (mem_sdiff.1 (hPR i he)).1
      · rw [mem_singleton] at he
        subst he
        exact hJE hf
    · intro he
      by_cases hj : e ∈ J
      · exact ⟨{e}, Or.inr ⟨e, hj, rfl⟩, mem_singleton_self e⟩
      · have : e ∈ univ.biUnion P := by
          rw [hcov]
          exact mem_sdiff.2 ⟨he, hj⟩
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 this
        exact ⟨P i, Or.inl ⟨⟨i, rfl⟩, ⟨e, hi⟩⟩, hi⟩
  · intro S hS
    simp only [mem_union, mem_filter, mem_image, mem_univ, true_and] at hS
    rcases hS with ⟨⟨i, rfl⟩, hne⟩ | ⟨e, -, rfl⟩
    · exact ⟨hne, Or.inr fun x => hpart i x⟩
    · exact ⟨singleton_nonempty e, Or.inl (card_singleton e)⟩

/-- Assembly: a `(2k+1)`-regular graph with an all-odd edge set `J` of budget
`|J| + k + 1 ≤ |V|` has an edge partition into at most `|V| - 1` nonempty parts, each a single
edge or meeting every vertex in `0` or `2` edges. -/
theorem partition_of_budget {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ x, G.degree x = 2 * k + 1)
    (hJ : ∃ J : Finset (Sym2 V), (↑J : Set (Sym2 V)) ⊆ G.edgeSet ∧
      boundary J = Finset.univ ∧ J.card + k + 1 ≤ Fintype.card V) :
    ∃ Q : Finset (Finset (Sym2 V)), Q.card + 1 ≤ Fintype.card V ∧
      (Q : Set (Finset (Sym2 V))).Pairwise Disjoint ∧
      Q.biUnion id = G.edgeFinset ∧
      ∀ P ∈ Q, P.Nonempty ∧ (P.card = 1 ∨ ∀ x, inc P x = 0 ∨ inc P x = 2) := by
  obtain ⟨J, hJsub, hbd, hcard⟩ := hJ
  have hJE : J ⊆ G.edgeFinset := fun e he => by
    rw [SimpleGraph.mem_edgeFinset]
    exact hJsub (mem_coe.2 he)
  obtain ⟨hloop, hdR⟩ := compl_split G k hdeg J hJE hbd
  obtain ⟨P, hdisj, hcov, hpart⟩ := parts_of_even (G.edgeFinset \ J) k hloop hdR
  obtain ⟨Q, hQc, hQd, hQu, hQp⟩ := assemble G.edgeFinset J k hJE P hdisj hcov hpart
  exact ⟨Q, by omega, hQd, hQu, hQp⟩

end OddReg
