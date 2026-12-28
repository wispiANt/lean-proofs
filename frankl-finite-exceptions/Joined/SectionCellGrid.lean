module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The end cells with boundaries ⌊jr/B⌋ and their finite count types. -/

open Finset

namespace Diffuse

def sectionCellBoundary (r B j : ℕ) : ℕ := j*r/B

def sectionCellIndex {r B : ℕ} (hr : 0 < r) (i : Fin (B*r)) : Fin (B^2) :=
  ⟨((i.val+1)*B-1)/r, by
    have hB : 0 < B := by
      by_contra! h
      have h' : B = 0 := Nat.eq_zero_of_le_zero h
      subst B
      simpa using i.isLt
    apply (Nat.div_lt_iff_lt_mul hr).mpr
    have h₁ : (i.val+1)*B ≤ (B*r)*B :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    have h₂ : (B*r)*B = B^2*r := by ring
    rw [← h₂]
    have hP : 0 < (i.val+1)*B := Nat.mul_pos (by omega) hB
    omega⟩

theorem sectionCellIndex_boundary {r B : ℕ} (hr : 0 < r) (i : Fin (B*r)) (j : Fin (B^2)) :
    sectionCellIndex hr i = j ↔
      sectionCellBoundary r B j.val ≤ i.val ∧ i.val < sectionCellBoundary r B (j.val+1) := by
  have hB : 0 < B := by
    by_contra! h
    have h' : B = 0 := Nat.eq_zero_of_le_zero h
    subst B
    simpa using i.isLt
  have hn : 0 < (i.val+1)*B := Nat.mul_pos (by omega) hB
  rw [Fin.ext_iff]
  change ((i.val+1)*B-1)/r = j.val ↔ j.val*r/B ≤ i.val ∧ i.val < (j.val+1)*r/B
  have hLeft : j.val*r/B ≤ i.val ↔ j.val*r < (i.val+1)*B := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hB]
  have hRight : i.val < (j.val+1)*r/B ↔ (i.val+1)*B ≤ (j.val+1)*r := by
    rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hB]
  rw [hLeft,hRight]
  constructor
  · intro h
    exact ⟨by
      have := (Nat.le_div_iff_mul_le hr).mp h.ge
      omega,by
      have hh : ((i.val+1)*B-1)/r < j.val+1 := by rw [h]; omega
      have := (Nat.div_lt_iff_lt_mul hr).mp hh
      omega⟩
  · rintro ⟨h₁,h₂⟩
    have hL : j.val ≤ ((i.val+1)*B-1)/r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
    have hR : ((i.val+1)*B-1)/r < j.val+1 := (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
    exact Nat.le_antisymm (by omega) hL

def sectionCellCounts {r B d : ℕ} (hr : 0 < r) (X : Finset (Bool × Fin (B*r)))
    (hd : X.card ≤ d) : Bool × Fin (B^2) → Fin (d+1) :=
  fun c => ⟨(X.filter fun x => (x.1,sectionCellIndex hr x.2) = c).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans hd)⟩

end Diffuse
