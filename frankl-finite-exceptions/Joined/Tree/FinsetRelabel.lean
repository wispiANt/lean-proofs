module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

variable {α : Type*} [DecidableEq α]

theorem swapFinset_straddle {T : Finset α} {x y : α}
    (hx : x ∈ T) (hy : y ∉ T) :
    T.map (Equiv.swap x y).toEmbedding = insert y (T.erase x) := by
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  ext a
  rw [mem_map_equiv]
  change Equiv.swap x y a ∈ T ↔ a ∈ insert y (T.erase x)
  by_cases ha : a = x
  · subst a
    simp [hy, hxy]
  · by_cases hb : a = y
    · subst a
      simp [hx]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      simp [ha, hb]

theorem swapFinset_fixed {T : Finset α} {x y : α} (h : x ∈ T ↔ y ∈ T) :
    T.map (Equiv.swap x y).toEmbedding = T := by
  ext a
  rw [mem_map_equiv]
  change Equiv.swap x y a ∈ T ↔ a ∈ T
  by_cases ha : a = x
  · subst a
    simpa using h.symm
  · by_cases hb : a = y
    · subst a
      simpa using h
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

end WindowTree
