module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Choosing one of four messages

A minimum transversal of size at least 36 can be marked in four parts.
After at most eight site deletions, an optimum still exists whose full
three-color lift avoids the deletions and uses only the requested marks.
-/

namespace AlonThree

variable {V : Type*}

/-- An unweighted hitting set for the maximum independent sets of the base graph. -/
def SelectorHits (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ I : Finset V, G.IsNIndepSet G.indepNum I → ∃ v ∈ I, v ∈ S

theorem selectorHits_iff [DecidableEq V] {G : SimpleGraph V} {S : Finset V} :
    SelectorHits G S ↔
      ∀ I : Finset V, G.IsNIndepSet G.indepNum I → (S ∩ I).Nonempty := by
  constructor
  · intro h I hI
    obtain ⟨v, hv, hs⟩ := h I hI
    exact ⟨v, Finset.mem_inter.mpr ⟨hs, hv⟩⟩
  · intro h I hI
    obtain ⟨v, hv⟩ := h I hI
    exact ⟨v, (Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩

/-- Choose a minimum transversal before assigning its messages. -/
theorem exists_minimum_selector [Fintype V] {G : SimpleGraph V} (h : 0 < G.indepNum) :
    ∃ S : Finset V, SelectorHits G S ∧
      ∀ T : Finset V, SelectorHits G T → S.card ≤ T.card := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Finset V, SelectorHits G S ∧ S.card = n := by
    refine ⟨_, Finset.univ, ?_, rfl⟩
    intro I hI
    have hpos : 0 < I.card := by rw [hI.card_eq]; exact h
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, hv, Finset.mem_univ _⟩
  obtain ⟨S, hS, hc⟩ := Nat.find_spec hex
  refine ⟨S, hS, fun T hT => ?_⟩
  rw [hc]
  exact Nat.find_min' hex ⟨T, hT, rfl⟩

/-- The labels matter only on `S`. An injection reserves nine distinct
vertices for each label, and the other vertices can be labeled arbitrarily. -/
theorem fourMessagePartition (S : Finset V) (hsize : 36 ≤ S.card) :
    ∃ ℓ : V → Fin 4, ∀ j : Fin 4, 9 ≤ (S.filter fun v => ℓ v = j).card := by
  classical
  have hc : Fintype.card (Fin 4 × Fin 9) ≤ Fintype.card ↥S := by
    simpa using hsize
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let ℓ : V → Fin 4 := fun v =>
    if h : v ∈ S then (Function.invFun e ⟨v, h⟩).1 else 0
  refine ⟨ℓ, fun j => ?_⟩
  have he (k : Fin 9) : ℓ (e (j, k)).val = j := by
    dsimp [ℓ]
    rw [ite_eq_left (e (j, k)).property]
    exact congrArg Prod.fst (Function.leftInverse_invFun e.injective (j, k))
  let f : Fin 9 → ↥(S.filter fun v => ℓ v = j) :=
    fun k => ⟨(e (j, k)).val, Finset.mem_filter.mpr ⟨(e (j, k)).property, he k⟩⟩
  have hf : Function.Injective f := by
    intro k k' h
    have hval := congrArg Subtype.val h
    change (e (j, k)).val = (e (j, k')).val at hval
    exact congrArg Prod.snd (e.injective (Subtype.ext hval))
  simpa using Fintype.card_le_of_injective f hf

/-- Given the message and up to eight deleted sites, take a maximum independent
set of the base avoiding all other messages and all projected deletions.
At least one of its vertices carries the prescribed message, so the full lift
contains that message in all three colors. -/
theorem fourMessageSelection {G : SimpleGraph V} {S : Finset V}
    (hS : SelectorHits G S)
    (hmin : ∀ T : Finset V, SelectorHits G T → S.card ≤ T.card)
    (hsize : 36 ≤ S.card) :
    ∃ ℓ : V → Fin 4, ∀ (j : Fin 4) (D : Finset (V × Fin 3)), D.card ≤ 8 →
      ∃ I : Finset V, G.IsNIndepSet G.indepNum I ∧
        Disjoint (I ×ˢ (Finset.univ : Finset (Fin 3))) D ∧
        (∃ v ∈ I, v ∈ S) ∧ (∀ v ∈ I, v ∈ S → ℓ v = j) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := fourMessagePartition S hsize
  refine ⟨ℓ, fun j D hD => ?_⟩
  let A := S.filter fun v => ℓ v = j
  let T := (S \ A) ∪ D.image Prod.fst
  have hA : A ⊆ S := Finset.filter_subset _ _
  have hsmall : T.card < S.card := by
    have ha : 9 ≤ A.card := hℓ j
    have hle := Finset.card_le_card hA
    have him : (D.image Prod.fst).card ≤ D.card := Finset.card_image_le
    refine lt_of_le_of_lt (Finset.card_union_le (S \ A) (D.image Prod.fst)) ?_
    rw [Finset.card_sdiff_of_subset hA]
    omega
  have hmiss : ¬ SelectorHits G T := fun ht => hsmall.not_ge (hmin T ht)
  unfold SelectorHits at hmiss
  push Not at hmiss
  obtain ⟨I, hI, avoids⟩ := hmiss
  refine ⟨I, hI, Finset.disjoint_left.mpr ?_, hS I hI, ?_⟩
  · intro x hx hdel
    exact avoids x.1 (Finset.mem_product.mp hx).1
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hdel, rfl⟩))
  · intro v hv hvs
    by_contra hne
    have hnot : v ∉ A := fun ha => hne (Finset.mem_filter.mp ha).2
    exact avoids v hv (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvs, hnot⟩))

end AlonThree
