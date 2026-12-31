module

public import AlonThree.Fibers
public import AlonThree.Selector

@[expose] public section

/-!
# Selectable blocks

The four messages use the same three colors. A message counts only if two
different colors carry it. This ensures that a vertex of any color conflicts
with a report whenever it conflicts with that message across distinct colors.
-/

namespace AlonThree

variable {V : Type*}

/-- Two sites of distinct colors carry the same message. -/
def Reports (color : V → Fin 3) (mark : V → Option (Fin 4)) (I : Finset V) (j : Fin 4) : Prop :=
  ∃ x ∈ I, ∃ y ∈ I, color x ≠ color y ∧ mark x = some j ∧ mark y = some j

/-- A set can contain marked sites and still be silent. -/
def Silent (color : V → Fin 3) (mark : V → Option (Fin 4)) (I : Finset V) : Prop :=
  ∀ j, ¬ Reports color mark I j

/-- A block of optimum size `s`, with room for `2 * L` extra deletions.
Silence incurs a loss of at least `loss` sites. -/
structure Block (V : Type*) [Fintype V] (G : SimpleGraph V) (s L loss : ℕ) where
  color : V → Fin 3
  proper : ∀ ⦃x y⦄, G.Adj x y → color x ≠ color y
  balanced : ∀ c d : Fin 3, (Finset.univ.filter fun x => color x = c).card =
    (Finset.univ.filter fun x => color x = d).card
  mark : V → Option (Fin 4)
  bad : Finset V → Prop
  increasing : ∀ ⦃E F⦄, E ⊆ F → bad E → bad F
  good_empty : ¬bad ∅
  positive : 0 < loss
  cap : ∀ I : Finset V, G.IsIndepSet I → I.card ≤ s
  silent : ∀ I : Finset V, G.IsIndepSet I → Silent color mark I → I.card + loss ≤ s
  select : ∀ E : Finset V, ¬bad E → ∀ D : Finset V, D.card ≤ 2 * L → ∀ j : Fin 4,
    ∃ I : Finset V, G.IsNIndepSet s I ∧ Disjoint I E ∧ Disjoint I D ∧
      ∀ x ∈ I, mark x = none ∨ mark x = some j

variable [Fintype V] {G : SimpleGraph V} {s L loss : ℕ}

/-- The block conditions force equality in the cap. -/
theorem Block.indepNum (B : Block V G s L loss) : G.indepNum = s := by
  obtain ⟨I, hI⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  obtain ⟨J, hJ, _⟩ := B.select ∅ B.good_empty ∅ (by simp) 0
  exact le_antisymm (hI.card_eq ▸ B.cap I hI.isIndepSet)
    (hJ.card_eq ▸ hJ.isIndepSet.card_le_indepNum)

/-- Every optimum using only the requested marks reports that message. -/
theorem Block.reports_requested (B : Block V G s L loss) {I : Finset V} {j : Fin 4}
    (hI : G.IsNIndepSet s I) (hmarks : ∀ x ∈ I, B.mark x = none ∨ B.mark x = some j) :
    Reports B.color B.mark I j := by
  by_contra hn
  have hs : Silent B.color B.mark I := by
    intro k hk
    obtain ⟨x, hx, _, _, _, h, _⟩ := id hk
    rcases hmarks x hx with hm | hm
    · rw [hm] at h
      contradiction
    · exact hn ((Option.some.inj (h.symm.trans hm)) ▸ hk)
  have h := B.silent I hI.isIndepSet hs
  rw [hI.card_eq] at h
  have := B.positive
  omega

/-- A base graph with strict local density above a third and hitting number
at least 36 supplies the initial block. Every nonempty erasure is declared bad. -/
theorem fiber_block (hd : ThirdDense G) (hp : 0 < G.indepNum)
    (hlarge : ∀ S : Finset V, SelectorHits G S → 36 ≤ S.card) :
    Nonempty (Block (V × Fin 3) (fiberGraph G) (G.indepNum * 3) 4 1) := by
  classical
  obtain ⟨S, hS, hmin⟩ := exists_minimum_selector hp
  obtain ⟨ℓ, choose⟩ := fourMessageSelection hS hmin (hlarge S hS)
  let mark : V × Fin 3 → Option (Fin 4) := fun p =>
    if p.1 ∈ S then some (ℓ p.1) else none
  refine ⟨{
    color := Prod.snd
    proper := fun _ _ h => h.2
    balanced := fun c d => (fiberGraph_color_card (V := V) c).trans
      (fiberGraph_color_card (V := V) d).symm
    mark := mark
    bad := fun E => E.Nonempty
    increasing := fun _ _ h he => he.mono h
    good_empty := by simp
    positive := by decide
    cap := fun _ h => h.card_le_indepNum.trans_eq (fiberGraph_indepNum hd)
    silent := ?_
    select := ?_
  }⟩
  · intro I hI hs
    by_contra hn
    obtain ⟨J, hJ, rfl⟩ := fiberGraph_rigid hd hI (by omega)
    obtain ⟨v, hv, hvs⟩ := hS J hJ
    exact hs (ℓ v) ⟨(v, 0), mem_fullLift.mpr hv, (v, 1), mem_fullLift.mpr hv,
      by exact (show (0 : Fin 3) ≠ 1 by decide), by simp [mark, hvs], by simp [mark, hvs]⟩
  · intro E he D hD j
    obtain ⟨I, hI, hdj, _, hm⟩ := choose j D hD
    refine ⟨fullLift I, ⟨fullLift_indep hI.isIndepSet, by rw [card_fullLift, hI.card_eq]⟩,
      Finset.disjoint_left.mpr (fun x _ hx => he ⟨x, hx⟩), hdj, ?_⟩
    intro x hx
    by_cases h : x.1 ∈ S
    · exact Or.inr (by simp [mark, h, hm x.1 (mem_fullLift.mp hx) h])
    · exact Or.inl (by simp [mark, h])

end AlonThree
