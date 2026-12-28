module

public import Joined.Location.EndTestConstruction

@[expose] public section

namespace Window.Location

open Finset

/-- A capped same-mesh operation applied to the uniformly deleted test
is dominated by the original capped test. -/
theorem capped_deletion_composition_le {L n d h h' : ℕ}
    (hd : d ≤ n) (hn : n ≤ L) (hh : h' ≤ h) (f : Test n)
    (hf : ShiftedTest (d := d) f) (X : Row L) (hX : X ∈ slice L d) :
    cappedTest (hd.trans hn) h' (deletionTest d f) X ≤ cappedTest hd h f X := by
  let x := X.orderEmbOfFin (mem_slice.mp hX)
  let y := capped_end_placement (hd.trans hn) h' x
  let Y := (univ : Finset (Fin d)).image y
  have hy : StrictMono y := capped_end_placement_strictMono _ _ _ x.strictMono
  have hY : Y.card = d := by
    rw [card_image_of_injective _ hy.injective,card_univ,Fintype.card_fin]
  have he : Y.orderEmbOfFin hY = y := by
    symm
    apply orderEmbOfFin_unique hY _ hy
    intro j
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have hDel := deletion_test_le_capped (h := 0) hd hn Y (mem_slice.mpr hY) f hf
  change deletionTest d f Y ≤ f (univ.image (capped_end_placement hd 0 (Y.orderEmbOfFin hY))) at hDel
  have hz : StrictMono (capped_end_placement hd 0 y) := capped_end_placement_strictMono _ _ _ hy
  rw [he] at hDel
  unfold cappedTest
  rw [dite_eq_left (mem_slice.mp hX),dite_eq_left (mem_slice.mp hX)]
  change deletionTest d f Y ≤ f (univ.image (capped_end_placement hd h x))
  refine hDel.trans (capped_end_test_dominates hd h x x.strictMono _ hz ?_ f hf)
  intro j
  have hyj : (y j).val ≤ (x j).val+h' := min_le_left _ _
  have hzj : (capped_end_placement hd 0 y j).val ≤ (y j).val := by
    rw [← Nat.add_zero (y j).val]
    exact min_le_left _ _
  exact hzj.trans (hyj.trans (Nat.add_le_add_left hh _))

/-- A prior end operation on the original mesh can use up part of
the cap before the homogeneous capped operation. -/
theorem capped_deletion_after_spend_le {L n d h i : ℕ}
    (hd : d ≤ n) (hn : n ≤ L) (f g : Test n) (hf : ShiftedTest (d := d) f)
    (hg : ShiftedTest (d := d) g)
    (hDom : ∀ Z ∈ slice n d, g Z ≤ cappedTest hd i f Z)
    (X : Row L) (hX : X ∈ slice L d) :
    cappedTest (hd.trans hn) h (deletionTest d g) X ≤ cappedTest hd (h+i) f X := by
  let x := X.orderEmbOfFin (mem_slice.mp hX)
  let y := capped_end_placement (hd.trans hn) h x
  let Y := (univ : Finset (Fin d)).image y
  have hy : StrictMono y := capped_end_placement_strictMono _ _ _ x.strictMono
  have hY : Y.card = d := by
    rw [card_image_of_injective _ hy.injective,card_univ,Fintype.card_fin]
  have he : Y.orderEmbOfFin hY = y := by
    symm
    apply orderEmbOfFin_unique hY _ hy
    intro j
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have hDel := deletion_test_le_capped (h := 0) hd hn Y (mem_slice.mpr hY) g hg
  change deletionTest d g Y ≤ g (univ.image (capped_end_placement hd 0 (Y.orderEmbOfFin hY))) at hDel
  let z := capped_end_placement hd 0 y
  let Z := univ.image z
  have hz : StrictMono z := capped_end_placement_strictMono _ _ _ hy
  have hZ : Z.card = d := by rw [card_image_of_injective _ hz.injective,card_univ,Fintype.card_fin]
  have heZ : Z.orderEmbOfFin hZ = z := by
    symm
    apply orderEmbOfFin_unique hZ _ hz
    intro j
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have hNext := hDom Z (mem_slice.mpr hZ)
  unfold cappedTest at hNext
  rw [dite_eq_left hZ,cappedPlacementRow,heZ] at hNext
  rw [he] at hDel
  have hLast : StrictMono (capped_end_placement hd i z) :=
    capped_end_placement_strictMono _ _ _ hz
  unfold cappedTest
  rw [dite_eq_left (mem_slice.mp hX),dite_eq_left (mem_slice.mp hX)]
  change deletionTest d g Y ≤ _
  refine (hDel.trans hNext).trans (capped_end_test_dominates hd (h+i) x x.strictMono _ hLast ?_ f hf)
  intro j
  have hyj : (y j).val ≤ (x j).val+h := min_le_left _ _
  have hzj : (z j).val ≤ (y j).val := by
    rw [← Nat.add_zero (y j).val]
    exact min_le_left _ _
  have hwj : (capped_end_placement hd i z j).val ≤ (z j).val+i := min_le_left _ _
  exact hwj.trans ((Nat.add_le_add_right (hzj.trans hyj) i).trans_eq (Nat.add_assoc _ _ _))

end Window.Location
