module

public import Joined.Location.WeightedContractionPath
public import Joined.Location.WeightedExpansionPath

@[expose] public section

namespace Window.Location

open Finset

/-- Following contractions by expansions gives a test pointwise below
the capped placement with the contraction budget. -/
theorem weighted_two_leg_capped {M h d : ℕ} (hd : d ≤ M)
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ)
    (hMass : ∀ j, ∑ k,w j k = 1) (hN : ∀ j k, 0 ≤ w j k)
    (mass : ℕ → ℕ → ℝ) (hMass' : ∀ j, ∑ k ∈ range (M+j),mass j k = 1)
    (hN' : ∀ j k, k ∈ range (M+j) → 0 ≤ mass j k)
    (f : Test (M+h)) (hf : ShiftedTest (d := d) f)
    (j : ℕ) (X : Row (M+j)) (hX : X.card = d) :
    let g : Test M := contractionPathFinal w f
    expansionPath mass g j X ≤
      f (cappedPlacementRow (hd.trans (Nat.le_add_right M h)) h X hX) := by
  intro g
  have hg : ShiftedTest (d := d) g := contraction_path_final_shifted w hMass hN f hf
  let x := X.orderEmbOfFin hX
  let y := capped_end_placement hd 0 x
  let Y := cappedPlacementRow hd 0 X hX
  have hy : StrictMono y := capped_end_placement_strictMono hd 0 x x.strictMono
  have hY : Y.card = d := by
    unfold Y cappedPlacementRow
    rw [card_image_of_injective _ hy.injective,card_univ,Fintype.card_fin]
  have hYeq : Y.orderEmbOfFin hY = y :=
    (orderEmbOfFin_unique hY (fun k => mem_image.mpr ⟨k,mem_univ _,rfl⟩) hy).symm
  let hd' : d ≤ M+h := hd.trans (Nat.le_add_right M h)
  let z := capped_end_placement hd' h y
  have hz : StrictMono z := capped_end_placement_strictMono hd' h y hy
  have hStep : g Y ≤ f (cappedPlacementRow hd' h Y hY) :=
    contraction_path_final_capped hd' w hMass hN f hf Y hY
  refine (weighted_expansion_path_capped hd mass hMass' hN' g hg j X hX).trans
    (hStep.trans ?_)
  unfold cappedPlacementRow
  simp only [hYeq]
  refine capped_end_test_dominates hd' h x x.strictMono z hz ?_ f hf
  intro k
  have hyk : (y k).val ≤ (x k).val := (min_le_left _ _).trans_eq (Nat.add_zero _)
  have hzk : (z k).val ≤ (y k).val+h := min_le_left _ _
  exact hzk.trans (Nat.add_le_add_right hyk _)

end Window.Location
