module

public import Joined.Tree.CompletedRoot

@[expose] public section

open Finset Window

namespace WindowTree

/-- Complementary intervals cover all entries of a finite order. -/
theorem prefix_suffix_cover {m n a b : ℕ} (σ : Fin m ↪ Fin n) (h : m ≤ a+b) :
    univ.map σ ⊆ orderPrefix σ a ∪ orderSuffix σ b := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := mem_map.mp hx
  by_cases hj : j.val < a
  · exact mem_union_left _ (mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩)
  · exact mem_union_right _
      (mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩)

/-- At the designated root, the two free intervals cover the free labels
and both top groups contain the prescribed repeats. The uncovered count
is therefore bounded by the holes plus the lost target labels. -/
theorem designated_root_contradiction {a : Parameters} {D : Family a.n}
    {m N ai bi ao bo r₁ r₂ upper budget₁ budget₂ : ℕ} (hD : Admissible a D)
    (inside holes repeats : Row a.n) (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n)
    (hfree : (univ : Row a.n) \ holes ⊆ (univ.map σ ∪ univ.map τ) ∪ repeats)
    (hi : m ≤ ai+bi) (ho : N ≤ ao+bo) (hr : r₁+r₂ = a.r)
    (hbudget : holes.card + budget₁ + budget₂ < a.t)
    (h₁ : upperRankRepair D inside r₁ a.d upper budget₁
      ((orderPrefix σ ai ∪ orderPrefix τ ao) ∪ repeats))
    (h₂ : upperRankRepair D inside r₂ a.d upper budget₂
      ((orderSuffix σ bi ∪ orderSuffix τ bo) ∪ repeats)) : False := by
  obtain ⟨r,t,n,d⟩ := a
  change r₁+r₂ = r at hr
  subst r
  obtain ⟨X,Y,hX,_,_,hY,hcost₁⟩ := h₁
  obtain ⟨Z,W,hZ,_,_,hW,hcost₂⟩ := h₂
  let pre : Fin (r₁+r₂) → Row n := Fin.addCases X Z
  let post : Fin (r₁+r₂) → Row n := Fin.addCases Y W
  let loss : Row n := univ.biUnion fun i => pre i \ post i
  let uncovered : Row n := univ.filter fun x => ∀ i, x ∉ post i
  have hcover (x : Fin n) (hx : x ∉ holes) : x ∈ univ.biUnion X ∨ x ∈ univ.biUnion Z := by
    have h := hfree (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
    rw [hX,hZ]
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · have hh := prefix_suffix_cover σ hi h
        grind
      · have hh := prefix_suffix_cover τ ho h
        grind
    · exact Or.inl (mem_union_right _ h)
  have hsub : uncovered ⊆ holes ∪ loss := by
    intro x hx
    have hmiss := (mem_filter.mp hx).2
    by_cases hh : x ∈ holes
    · exact mem_union_left _ hh
    · apply mem_union_right
      apply mem_biUnion.mpr
      rcases hcover x hh with h | h
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
        exact ⟨Fin.castAdd r₂ i, mem_univ _, mem_sdiff.mpr
          ⟨by simpa [pre] using hi, hmiss _⟩⟩
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
        exact ⟨Fin.natAdd r₁ i, mem_univ _, mem_sdiff.mpr
          ⟨by simpa [pre] using hi, hmiss _⟩⟩
  have hpost (i : Fin (r₁+r₂)) : post i ∈ D :=
    Fin.addCases (fun j => by simpa [post] using hY j) (fun j => by simpa [post] using hW j) i
  have ht : t ≤ uncovered.card := hD.2 post hpost
  have hloss : loss.card ≤ budget₁+budget₂ := by
    refine card_biUnion_le.trans ?_
    rw [Fin.sum_univ_add]
    simpa [pre,post] using add_le_add hcost₁ hcost₂
  have h := (card_le_card hsub).trans (card_union_le _ _)
  change holes.card + budget₁ + budget₂ < t at hbudget
  omega

end WindowTree
