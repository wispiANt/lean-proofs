module

public import Mathlib.Tactic
public import Joined.Window.Basic

@[expose] public section

open Finset
open Window

namespace WindowRanks

/-- Positive rank mass and missing nonpositive rank mass are the two sides of
the symmetric difference from the block at the pure split. -/
theorem pureMassDecomposition (a : Parameters) (K : ℕ) (D : Family a.n)
    (hD : D ⊆ slice a.n a.d) :
    let split := Split.pure a K
    split.upper D 0 = ((D \ block a K).card : ℝ) / (slice a.n a.d).card ∧
    split.lowerMissing D 0 = ((block a K \ D).card : ℝ) / (slice a.n a.d).card := by
  have hlow (X : Row a.n) :
      (Split.pure a K).offset X ≤ 0 ↔ prefixCount (width a K) X ≤ K := by
    simp only [Split.offset, Split.pure]
    omega
  constructor
  · unfold Split.upper density
    congr 3
    ext X
    simp only [mem_filter, mem_sdiff, mem_block, Nat.cast_zero]
    constructor
    · rintro ⟨_, hmem, hpos⟩
      exact ⟨hmem, fun h => (not_le_of_gt hpos) ((hlow X).mpr h.2)⟩
    · rintro ⟨hmem, hblock⟩
      have hslice := hD hmem
      refine ⟨hslice, hmem, lt_of_not_ge fun hlow' => hblock ⟨mem_slice.mp hslice, ?_⟩⟩
      exact (hlow X).mp hlow'
  · unfold Split.lowerMissing density
    congr 3
    ext X
    simp [hlow, mem_block, Window.mem_slice, and_comm, and_left_comm]

/-- Size comparison at a pure split, used at the start of §22.4 and in §23.1(ii). -/
theorem lowerMissing_le_upper (a : Parameters) (K : ℕ) (D : Family a.n)
    (hD : D ⊆ slice a.n a.d) (hsize : (block a K).card ≤ D.card) :
    (Split.pure a K).lowerMissing D 0 ≤ (Split.pure a K).upper D 0 := by
  obtain ⟨hu, hd⟩ := pureMassDecomposition a K D hD
  have hsubB : block a K ∩ D ⊆ block a K := inter_subset_left
  have hsubD : block a K ∩ D ⊆ D := inter_subset_right
  have hB := card_sdiff_add_card_eq_card hsubB
  have hE := card_sdiff_add_card_eq_card hsubD
  rw [show block a K \ (block a K ∩ D) = block a K \ D by
    ext X
    simp] at hB
  rw [show D \ (block a K ∩ D) = D \ block a K by
    ext X
    simp] at hE
  rw [hu, hd]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show _ ≤ _ by omega)) (Nat.cast_nonneg _)

/-- The absorption of the error term in §22.4. -/
theorem missing_mass_absorption (a : Parameters) (K : ℕ) (D : Family a.n)
    (hD : D ⊆ slice a.n a.d) (hsize : (block a K).card ≤ D.card) (A : ℝ)
    (htail : (Split.pure a K).upper D 0 ≤ A + (Split.pure a K).lowerMissing D 0 / 2) :
    (Split.pure a K).lowerMissing D 0 ≤ A + A :=
  by linarith [lowerMissing_le_upper a K D hD hsize]

/-- §23.1(ii), once the shifted-split tail argument gives strict absorption at the pure split. -/
theorem dense_boundary_unshifted (a : Parameters) (K : ℕ) (D : Family a.n)
    (hD : D ⊆ slice a.n a.d) (hsize : (block a K).card ≤ D.card) {factor : ℝ}
    (hfactor : factor < 1)
    (htail : (Split.pure a K).upper D 0 ≤ factor * (Split.pure a K).lowerMissing D 0) :
    D = block a K := by
  obtain ⟨hu, hd⟩ := pureMassDecomposition a K D hD
  have hle := lowerMissing_le_upper a K D hD hsize
  rw [hu, hd] at htail hle
  by_cases he : (slice a.n a.d).card = 0
  · rw [card_eq_zero.mp he] at hD
    have hb : block a K ⊆ slice a.n a.d := filter_subset _ _
    rw [card_eq_zero.mp he] at hb
    exact (subset_empty.mp hD).trans (subset_empty.mp hb).symm
  have hpos : (0 : ℝ) < (slice a.n a.d).card := by exact_mod_cast Nat.pos_of_ne_zero he
  have hd' : 0 ≤ ((block a K \ D).card : ℝ) / (slice a.n a.d).card := by positivity
  have hzero : ((block a K \ D).card : ℝ) / (slice a.n a.d).card = 0 := by
    by_contra hn
    have hstrict := mul_lt_mul_of_pos_right hfactor (lt_of_le_of_ne hd' (Ne.symm hn))
    linarith
  have hzero' : ((D \ block a K).card : ℝ) / (slice a.n a.d).card = 0 := by
    apply le_antisymm _ (by positivity)
    simpa [hzero] using htail
  have hcardB : (block a K \ D).card = 0 := by
    exact_mod_cast ((div_eq_zero_iff.mp hzero).resolve_right hpos.ne')
  have hcardD : (D \ block a K).card = 0 := by
    exact_mod_cast ((div_eq_zero_iff.mp hzero').resolve_right hpos.ne')
  exact le_antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hcardD))
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hcardB))

end WindowRanks

namespace WindowRanks

/-- The covering contradiction in the completion principle of §23.1.
A target can differ from its actual accepted row. Only the lost target
labels and the removed labels contribute to the uncovered count. -/
theorem completion_contradiction {a : Parameters} {D : Family a.n}
    (hD : Admissible a D) {h remainder : ℕ} (hsplit : h + remainder = a.r)
    (rows : Fin (h + remainder) → Row a.n) (targets : Fin h → Row a.n)
    (holes : Row a.n) (haccepted : ∀ i, rows i ∈ D)
    (hcover : ∀ x ∉ holes, (∃ i, x ∈ targets i) ∨
      (∃ j : Fin remainder, x ∈ rows (Fin.natAdd h j)))
    (hbudget : holes.card + (∑ i, (targets i \ rows (Fin.castAdd remainder i)).card) < a.t) :
    False := by
  let lost := univ.biUnion fun i => targets i \ rows (Fin.castAdd remainder i)
  let uncovered : Row a.n := univ.filter fun x => ∀ j, x ∉ rows j
  have hsubset : uncovered ⊆ holes ∪ lost := by
    intro x hx
    have hmiss := (mem_filter.mp hx).2
    by_cases hhole : x ∈ holes
    · exact mem_union_left _ hhole
    rcases hcover x hhole with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨i, mem_univ _, mem_sdiff.mpr ⟨hi, hmiss (Fin.castAdd remainder i)⟩⟩)
    · exact (hmiss _ hj).elim
  have hlt : uncovered.card < a.t :=
    ((card_le_card hsubset).trans (card_union_le _ _)).trans_lt
      ((Nat.add_le_add_left (card_biUnion_le) _).trans_lt hbudget)
  have hge := hD.2 (fun i => rows (Fin.cast hsplit.symm i)) (fun i => haccepted _)
  have heq : (univ.filter fun x => ∀ i : Fin a.r, x ∉ rows (Fin.cast hsplit.symm i)) =
      uncovered := by
    ext x
    simp only [uncovered, mem_filter, mem_univ, true_and]
    constructor
    · intro hall j
      simpa using hall (Fin.cast hsplit j)
    · intro hall i
      exact hall _
  rw [heq] at hge
  exact (not_lt_of_ge hge) hlt

end WindowRanks
