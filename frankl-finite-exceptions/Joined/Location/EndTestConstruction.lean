module

public import Joined.Location.CellPartition
public import Joined.Location.CellTest
public import Joined.Location.DeletionOrder
public import Joined.Location.ExpansionOrder

@[expose] public section

namespace Window.Location

open Finset

/-- The extremal capped placement, set to zero off the input slice. -/
noncomputable def cappedTest {L n d : ℕ} (hd : d ≤ n) (h : ℕ) (f : Test n) : Test L :=
  fun X => if hX : X.card = d then f (cappedPlacementRow hd h X hX) else 0

theorem capped_test_shifted {L n d : ℕ} (hd : d ≤ n) (h : ℕ) (f : Test n)
    (hf : ShiftedTest (d := d) f) : ShiftedTest (d := d) (cappedTest (L := L) hd h f) := by
  have hm (X : Row L) (hX : X.card = d) :
      cappedPlacementRow hd h X hX ∈ slice n d := by
    rw [mem_slice,cappedPlacementRow,card_image_of_injective _ (capped_end_placement_strictMono
      hd h (X.orderEmbOfFin hX) (X.orderEmbOfFin hX).strictMono).injective,card_univ,Fintype.card_fin]
  constructor
  · intro X hX
    rw [cappedTest,dite_eq_left (mem_slice.mp hX)]
    exact hf.1 _ (hm X (mem_slice.mp hX))
  · intro X hX x hx y hy hxy
    have hX' := mem_slice.mp hX
    have hY := (card_rightShift hx hy).trans hX'
    rw [cappedTest,cappedTest,dite_eq_left hX',dite_eq_left hY]
    exact capped_end_test_monotone hd h _ _ (X.orderEmbOfFin hX').strictMono
      ((rightShift X x y).orderEmbOfFin hY).strictMono
      (order_of_prefix_count_le X _ hX' hY (fun _ => prefixCount_rightShift_le hx hy hxy)) f hf

theorem averaged_deletion_le_capped {L n d : ℕ} (hd : d ≤ n) (hn : n ≤ L) (h q : ℕ)
    (f : Test n) (hf : ShiftedTest (d := d) f) (X : Row L) (hX : X ∈ slice L d) :
    cellAverageTest (cellIndex q) (deletionTest d f) X ≤
      cellAverageTest (cellIndex q) (cappedTest hd h f) X := by
  apply cell_average_test_mono _ _ _ _ X hX
  intro Y hY
  rw [cappedTest,dite_eq_left (mem_slice.mp hY)]
  exact deletion_test_le_capped hd hn Y hY f hf

private theorem preserve_cut_map {L b : ℕ} (π : Equiv.Perm (Fin L))
    (hp : ∀ x : Fin L, (π x).val < b ↔ x.val < b) :
    (initialSegment L b).map π.toEmbedding = initialSegment L b := by
  ext x
  simp only [mem_map_equiv,mem_initialSegment]
  simpa using (hp (π.symm x)).symm

/-- The concrete cell-averaged capped test retains the uncovered-label
budget. This also applies to any test dominated by it. -/
theorem averaged_capped_support {L q : ℕ} (hq : 0 < q) (hqL : q ≤ L)
    (a : Parameters) (hn : a.n ≤ L) (D : Family a.n) (hD : Shifted D) (hA : Admissible a D)
    (h : ℕ) (hd : a.d ≤ a.n) (hslack : h+2*q ≤ a.t)
    (X : Fin a.r → Row L) (hX : ∀ i, (X i).card = a.d)
    (hpos : ∀ i, 0 < cellAverageTest (cellIndex q) (cappedTest hd h (familyTest D)) (X i)) :
    a.t-h-2*q ≤ ((univ : Row L) \ univ.biUnion X).card := by
  classical
  choose π hπ hG using fun i => cell_average_support (cellIndex q) _ (X i) (hpos i)
  let B := (range (L+1)).filter fun b => ∀ ρ ∈ cellPermutations (cellIndex (L := L) q),
    ∀ x, (ρ x).val < b ↔ x.val < b
  have hB : ∀ b ∈ B, b ≤ L := fun b hb => Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)
  have hRound (v : ℕ) (hv : h ≤ v) (hvn : v ≤ a.n) :
      ∃ b ∈ B, b+h ≤ v ∧ v ≤ b+h+2*q := by
    by_cases hCut : v-h < L
    · obtain ⟨b,hb,hgap,hperm⟩ := cut_at_cell_boundary hq hqL hCut
      refine ⟨b, mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega,by omega⟩
      exact fun ρ hρ => hperm ρ (mem_filter.mp hρ).2
    · have hvL : v-h = L := by omega
      refine ⟨L,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega,by omega⟩
      intro ρ _ x
      exact iff_of_true (ρ x).isLt x.isLt
  apply capped_support_admissible a D hD hA L h (2*q) hd hslack B hB hRound X hX π
  · exact fun i b hb => preserve_cut_map (π i) ((mem_filter.mp hb).2 (π i) (hπ i))
  · intro i
    have hi := hG i
    rw [cappedTest,dite_eq_left (by rw [card_map,hX])] at hi
    by_contra hn'
    simp [familyTest,hn'] at hi

end Window.Location
