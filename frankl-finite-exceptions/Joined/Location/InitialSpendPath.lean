module

public import Joined.Location.EndTestConstruction
public import Joined.Location.GeneralWeightedPath
public import Joined.Location.LocationClipIntervals

@[expose] public section

namespace Window.Location

open Finset

/-- Applying a cap to a test that has already spent part of the
displacement allowance uses at most the sum of the two spends. -/
theorem capped_after_spend_le {L n d h i : ℕ}
    (hd : d ≤ n) (f g : Test n) (hf : ShiftedTest (d := d) f)
    (hDom : ∀ Z ∈ slice n d, g Z ≤ cappedTest hd i f Z)
    (X : Row L) (hX : X ∈ slice L d) :
    cappedTest hd h g X ≤ cappedTest hd (h+i) f X := by
  let x := X.orderEmbOfFin (mem_slice.mp hX)
  let z := capped_end_placement hd h x
  let Z := univ.image z
  have hz : StrictMono z := capped_end_placement_strictMono _ _ _ x.strictMono
  have hZ : Z.card = d := by rw [card_image_of_injective _ hz.injective,card_univ,Fintype.card_fin]
  have heZ : Z.orderEmbOfFin hZ = z := by
    symm
    apply orderEmbOfFin_unique hZ _ hz
    intro j
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have hNext := hDom Z (mem_slice.mpr hZ)
  rw [cappedTest,dite_eq_left hZ,cappedPlacementRow,heZ] at hNext
  have hLast : StrictMono (capped_end_placement hd i z) :=
    capped_end_placement_strictMono _ _ _ hz
  unfold cappedTest
  rw [dite_eq_left (mem_slice.mp hX),dite_eq_left (mem_slice.mp hX)]
  change g Z ≤ _
  refine hNext.trans (capped_end_test_dominates hd (h+i) x x.strictMono _ hLast ?_ f hf)
  intro j
  have hzj : (z j).val ≤ (x j).val+h := min_le_left _ _
  have hwj : (capped_end_placement hd i z j).val ≤ (z j).val+i := min_le_left _ _
  exact hwj.trans ((Nat.add_le_add_right hzj i).trans_eq (Nat.add_assoc _ _ _))

/-- The initial mean gain and the residual cap gain fit together in
the original concrete gain budget. -/
theorem location_cap_gain_after_spend {s : Sequence} (hs : s.Base) (ε : ℝ) (j i : ℕ)
    (h₀ : locationEndSteps (s.params j) ε ≤ (s.params j).t)
    (hSpend : i ≤ locationEndSteps (s.params j) ε)
    (g : Test (s.params j).n) (hg : ShiftedTest (d := (s.params j).d) g)
    (hf : ShiftedTest (d := (s.params j).d) (familyTest (s.family j))) :
    let a := s.params j
    let h := locationEndSteps a ε-i
    let hh : h ≤ a.t := (Nat.sub_le _ _).trans h₀
    let hd : a.d ≤ a.n := (Nat.le_add_left _ _).trans (hs.1 j).1.2.2
    let f := familyTest (s.family j)
    (∀ X ∈ slice a.n a.d, g X ≤ cappedTest hd i f X) →
    0 ≤ pathCapGain hs j h hh g ∧
    expectation (slice a.n a.d) g-expectation (slice a.n a.d) f+
      pathCapGain hs j h hh g ≤ locationGain hs ε j := by
  intro a h hh hd f hDom
  let L := a.r*a.d
  have hn : a.n ≤ L := by exact_mod_cast sub_nonneg.mp (hs.1 j).2.2.1
  have hCap := fun X hX => capped_after_spend_le (L := L) (h := h) hd f g hf hDom X hX
  have hResidual : 0 ≤ pathCapGain hs j h hh g := by
    unfold pathCapGain
    apply sub_nonneg.mpr
    rw [← deletion_test_mean hd hn g]
    unfold expectation
    exact div_le_div_of_nonneg_right (sum_le_sum fun X hX => by
      rw [cappedTest,dite_eq_left (mem_slice.mp hX)]
      exact deletion_test_le_capped (h := h) hd hn X hX g hg) (Nat.cast_nonneg _)
  have hGain : locationGain hs ε j =
      expectation (slice L a.d) (cappedTest hd (locationEndSteps a ε) f)-
      expectation (slice a.n a.d) f := by
    unfold locationGain HomogeneousSequence.average
    change expectation (slice L a.d) (locationG0 s hs ε j)-expectation (slice L a.d) (locationF0 s ε j) = _
    unfold locationG0 locationF0
    rw [cell_average_mean,cell_average_mean,deletion_test_mean hd hn]
  have hUpper : expectation (slice L a.d) (cappedTest hd h g) ≤
      expectation (slice L a.d) (cappedTest hd (locationEndSteps a ε) f) := by
    unfold expectation
    exact div_le_div_of_nonneg_right (sum_le_sum fun X hX => by
      have hh' : h+i = locationEndSteps a ε := Nat.sub_add_cancel hSpend
      exact (hh' ▸ hCap X hX)) (Nat.cast_nonneg _)
  refine ⟨hResidual,?_⟩
  rw [hGain]
  unfold pathCapGain
  dsimp only
  linarith only [hUpper]

end Window.Location
