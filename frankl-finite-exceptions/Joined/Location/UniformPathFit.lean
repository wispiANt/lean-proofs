module

public import Joined.Location.InsertionApproximation

@[expose] public section

namespace Window.Location

open Finset

/-- Approximation through a contraction leg followed by expansion.
The fitted score on each mesh is compared directly with the original
long-mesh halfspace, so errors do not accumulate one step at a time. -/
theorem two_leg_fit_of_uniform {k l m L d : ℕ}
    (hd : d ≤ k) (hkl : k ≤ l) (hkm : k ≤ m) (hlL : l ≤ L) (hmL : m ≤ L)
    (f : Test l) (g : Test k) (F Hₘ : Test m) (Hₖ : Test k) (H : Test L)
    (hHₘ : ∀ X ∈ slice m d, Hₘ X = 0 ∨ Hₘ X = 1)
    (hHₖ : ∀ X ∈ slice k d, Hₖ X = 0 ∨ Hₖ X = 1) :
    testDistance d F Hₘ ≤
      testDistance d F (deletionTest d g)+
      testDistance d g (insertionTest f)+
      testDistance d f (insertionTest H)+
      3*testDistance d (insertionTest H) Hₘ+
      2*testDistance d (insertionTest H) Hₖ := by
  let Iₗ : Test l := insertionTest H
  let Iₘ : Test m := insertionTest H
  let Iₖ : Test k := insertionTest H
  have h₁ : testDistance d g Iₖ ≤
      testDistance d g (insertionTest f)+testDistance d f Iₗ := by
    have h := insertion_test_distance_le hd hkl f Iₗ
    rw [insertion_test_composition hkl hlL H] at h
    exact (test_distance_triangle (d := d) g (insertionTest f) Iₖ).trans (add_le_add (le_refl _) h)
  have h₂ : testDistance d Iₖ (insertionTest Hₘ) ≤ testDistance d Iₘ Hₘ := by
    have h := insertion_test_distance_le hd hkm Iₘ Hₘ
    rw [insertion_test_composition hkm hmL H] at h
    exact h
  have h₃ : testDistance d (insertionTest Hₘ) Hₖ ≤
      testDistance d Iₘ Hₘ+testDistance d Iₖ Hₖ := by
    have h₂' : testDistance d (insertionTest Hₘ) Iₖ ≤ testDistance d Iₘ Hₘ := by
      unfold testDistance at h₂ ⊢
      simp_rw [abs_sub_comm (insertionTest Hₘ _)] at ⊢
      exact h₂
    exact (test_distance_triangle (d := d) (insertionTest Hₘ) Iₖ Hₖ).trans (add_le_add h₂' (le_refl _))
  have h₄ : testDistance d (deletionTest d (insertionTest (n := k) Hₘ)) Hₘ ≤
      2*testDistance d (insertionTest Hₘ) Hₖ :=
    uniform_round_trip_binary_loss hd hkm Hₘ Hₖ hHₘ hHₖ
  have h₅ : testDistance d (deletionTest (L := m) d g) (deletionTest d (insertionTest Hₘ)) ≤
      testDistance d g (insertionTest Hₘ) :=
    deletion_test_distance_le hd hkm g (insertionTest Hₘ)
  have h₆ := test_distance_triangle (d := d) F (deletionTest d g) Hₘ
  have h₇ := test_distance_triangle (d := d) (deletionTest (L := m) d g)
    (deletionTest d (insertionTest (n := k) Hₘ)) Hₘ
  have h₈ := test_distance_triangle (d := d) g Iₖ (insertionTest Hₘ)
  change testDistance d F Hₘ ≤ testDistance d F (deletionTest d g)+
      testDistance d g (insertionTest f)+testDistance d f Iₗ+
      3*testDistance d Iₘ Hₘ+2*testDistance d Iₖ Hₖ
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

end Window.Location
