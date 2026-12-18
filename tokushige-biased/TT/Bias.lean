module

public import TT.Closure
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Adapted from the companion two-point proof, the two-point module Bias.
 Lowering the inclusion bias for increasing families. -/
namespace TT
open Finset
variable {n : ℕ} {p c : ℝ}

theorem scalar_bias {x y : ℝ} (hp : 0 < p) (hu : p ≤ 1) (hc : 1 ≤ c)
    (hx : 0 ≤ x) (hy : x ≤ y) :
    (1-p^c)*x^c+p^c*y^c ≤ ((1-p)*x+p*y)^c := by
  have hc' : 0 < c := by linarith
  rcases (hx.trans hy).eq_or_lt with he|he
  · have : x = 0 := by linarith
    simp [this, ← he,Real.zero_rpow hc'.ne']
  let z := (1-p)*x+p*y
  have hz : 0 < z := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) hx)
    (mul_pos hp he)
  have hsub : x ≤ z := by unfold z; nlinarith
  have ha : 0 ≤ x/z := by positivity
  have hb : 0 ≤ 1-x/z := sub_nonneg.mpr ((div_le_one hz).mpr hsub)
  have h := (convexOn_rpow hc).2 (show p ∈ Set.Ici (0 : ℝ) from hp.le)
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) from Set.mem_Ici.mpr zero_le_one) ha hb (by ring)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at h
  have e : x/z*p+(1-x/z) = p*y/z := by
    field_simp
    unfold z
    ring
  rw [e,Real.div_rpow (by positivity) hz.le,Real.mul_rpow hp.le he.le] at h
  have ht := Real.rpow_le_self_of_le_one ha ((div_le_one hz).mpr hsub) hc
  rw [Real.div_rpow hx hz.le] at ht
  have hd : 0 < z^c := by positivity
  have h1 := (div_le_iff₀ hd).mp h
  have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp ht)
    (sub_nonneg.mpr ((Real.rpow_le_self_of_le_one hp.le hu hc).trans hu))
  change _ ≤ z^c
  linarith

def Increasing (F : Family n) := ∀ X ∈ F, ∀ Y, X ⊆ Y → Y ∈ F

theorem mass_nonneg (hp : 0 ≤ p) (hu : p ≤ 1) (F : Family n) : 0 ≤ mass p F :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _)

theorem mass_mono (hp : 0 < p) (hu : p < 1) {F G : Family n} (h : F ⊆ G) :
    mass p F ≤ mass p G := by
  by_cases he : G ⊆ F
  · rw [Subset.antisymm h he]
  exact (mass_strict hp hu ⟨h,he⟩).le

theorem lower_bias (hp : 0 < p) (hu : p < 1) (hc : 1 ≤ c) (F : Family n)
    (h : Increasing F) : mass (p^c) F ≤ (mass p F)^c := by
  induction n with
  | zero =>
    have he : ∀ X : Finset (Fin 0), X = ∅ := fun X => by ext i; exact Fin.elim0 i
    by_cases hf : ∅ ∈ F
    · have : F = {∅} := by ext X; rw [he X]; simp [hf]
      simp [this,mass]
    · have : F = ∅ := by ext X; rw [he X]; simp [hf]
      simp [this,mass,Real.zero_rpow (show c ≠ 0 by linarith)]
  | succ n ih =>
    have ha : Increasing (absent F) := fun X hx Y hy =>
      mem_absent.mpr (h _ (mem_absent.mp hx) _ (map_subset_map.mpr hy))
    have hb : Increasing (present F) := fun X hx Y hy =>
      mem_present.mpr (h _ (mem_present.mp hx) _
        (insert_subset_insert _ (map_subset_map.mpr hy)))
    have hs : absent F ⊆ present F := fun X hx =>
      mem_present.mpr (h _ (mem_absent.mp hx) _ (subset_insert _ _))
    rw [mass_split, mass_split p]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih _ ha)
      (sub_nonneg.mpr ((Real.rpow_le_self_of_le_one hp.le hu.le hc).trans hu.le)))
      (mul_le_mul_of_nonneg_left (ih _ hb) (by positivity))).trans
      (scalar_bias hp hu.le hc (mass_nonneg hp.le hu.le _) (mass_mono hp hu hs))

end TT
