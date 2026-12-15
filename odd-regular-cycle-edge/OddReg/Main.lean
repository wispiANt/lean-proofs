module

public import Mathlib
public import OddReg.Defs
public import OddReg.Final

@[expose] public section

/-!
# Conjecture 6.4 for every `k`

`k ≥ 1` is `OddReg.conjecture_6_4`. For `k = 0` the graph is 1-regular: its `n / 2` edges,
each a part of its own, give `n / 2 ≤ n - 1` parts (`n` is even and positive).
`Solution.lean` restates the Challenge theorem and applies `OddReg.Main.conjecture_6_4`.
-/

namespace OddReg.Main

open Finset CycleEdge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k = 0`: every edge as its own part. -/
theorem decomposition_one_regular [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 2 * 0 + 1) :
    ∃ Q : Finset (Finset (Sym2 V)), IsCycleEdgeDecomposition G Q ∧
      Q.card + 1 ≤ Fintype.card V := by
  refine ⟨G.edgeFinset.image fun e => {e}, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro P hP P' hP' hne
    simp only [coe_image, Set.mem_image, mem_coe] at hP hP'
    obtain ⟨e, -, rfl⟩ := hP
    obtain ⟨e', -, rfl⟩ := hP'
    exact disjoint_singleton.mpr fun h => hne (h ▸ rfl)
  · ext e
    constructor
    · intro he
      obtain ⟨P, hP, heP⟩ := mem_biUnion.mp he
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hP
      simp only [id_eq, mem_singleton] at heP
      rw [heP]
      exact hf
    · intro he
      exact mem_biUnion.mpr ⟨{e}, mem_image.mpr ⟨e, he, rfl⟩, mem_singleton_self e⟩
  · intro P hP
    obtain ⟨e, -, rfl⟩ := mem_image.mp hP
    exact ⟨singleton_nonempty e, Or.inl (card_singleton e)⟩
  · rw [card_image_of_injective _ singleton_injective]
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg, sum_const, card_univ, smul_eq_mul] at h
    have hn : 0 < Fintype.card V := Fintype.card_pos
    omega

/-- Conjecture 6.4 for every `k`. -/
theorem conjecture_6_4 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hreg : G.IsRegularOfDegree (2 * k + 1)) :
    fre G ≤ Fintype.card V - 1 := by
  have hdeg : ∀ x, G.degree x = 2 * k + 1 := fun x => hreg.degree_eq x
  obtain ⟨Q, hQ, hc⟩ : ∃ Q : Finset (Finset (Sym2 V)), IsCycleEdgeDecomposition G Q ∧
      Q.card + 1 ≤ Fintype.card V := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact decomposition_one_regular G hdeg
    · obtain ⟨Q, hc, hd, hu, hp⟩ := OddReg.conjecture_6_4 G k hk hdeg
      exact ⟨Q, ⟨hd, hu, hp⟩, hc⟩
  have : fre G ≤ Q.card := Nat.sInf_le ⟨Q, hQ, rfl⟩
  omega

end OddReg.Main
