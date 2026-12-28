module

public import Joined.Location.EndPlacement
public import Joined.Location.EndTests
public import Joined.Location.OriginalPrefixWitness

@[expose] public section

namespace Window.Location

open Finset

/-- Capped placement on an actual row of the prescribed size. -/
def cappedPlacementRow {L n d : ℕ} (hd : d ≤ n) (h : ℕ)
    (X : Row L) (hX : X.card = d) : Row n :=
  univ.image (capped_end_placement hd h (X.orderEmbOfFin hX))

theorem capped_placement_prefix {L n d h b v : ℕ}
    (X : Row L) (hX : X.card = d) (hd : d ≤ n) (hb : b+h ≤ v) :
    prefixCount b X ≤ prefixCount v (cappedPlacementRow hd h X hX) := by
  let x := X.orderEmbOfFin hX
  let y := capped_end_placement hd h x
  have hx := x.strictMono
  have hy := capped_end_placement_strictMono hd h x hx
  have hmove (i : Fin d) : (y i).val ≤ (x i).val+h := min_le_left _ _
  have h := ordered_end_prefix_count x y hx hy hmove hb
  rw [image_orderEmbOfFin_univ] at h
  exact h

private theorem prefix_count_invariant {L b : ℕ} (X : Row L) (π : Equiv.Perm (Fin L))
    (hπ : (initialSegment L b).map π.toEmbedding = initialSegment L b) :
    prefixCount b (X.map π.toEmbedding) = prefixCount b X := by
  unfold prefixCount
  conv_lhs => arg 1; arg 2; rw [← hπ]
  rw [← map_inter,card_map]

/-- The support of the cell-averaged capped test has the additional
uncovered-label slack in §19.4(b). Permutations are required to preserve
each cell boundary used in rounding. -/
theorem capped_support_admissible (a : Parameters) (D : Family a.n)
    (hD : Shifted D) (hA : Admissible a D)
    (L h gap : ℕ) (hd : a.d ≤ a.n) (hslack : h+gap ≤ a.t)
    (B : Finset ℕ) (hB : ∀ b ∈ B, b ≤ L)
    (hRound : ∀ v, h ≤ v → v ≤ a.n → ∃ b ∈ B, b+h ≤ v ∧ v ≤ b+h+gap)
    (X : Fin a.r → Row L) (hX : ∀ i, (X i).card = a.d)
    (π : Fin a.r → Equiv.Perm (Fin L))
    (hπ : ∀ i b, b ∈ B → (initialSegment L b).map (π i).toEmbedding = initialSegment L b)
    (hCap : ∀ i, cappedPlacementRow hd h ((X i).map (π i).toEmbedding)
      (by rw [card_map,hX]) ∈ D) :
    a.t-h-gap ≤ ((univ : Row L) \ univ.biUnion X).card := by
  let Y (i : Fin a.r) := cappedPlacementRow hd h ((X i).map (π i).toEmbedding)
    (by rw [card_map,hX])
  obtain ⟨v,hv,hW⟩ := prefix_witness a D hD hA Y hCap
  have hh : h ≤ v := by omega
  obtain ⟨b,hb,hbv,hgap⟩ := hRound v hh hv
  refine end_test_witness (hB b hb) (fun i => ?_) hgap hslack hW
  rw [← prefix_count_invariant (X i) (π i) (hπ i b hb)]
  exact capped_placement_prefix _ _ hd hbv

end Window.Location
