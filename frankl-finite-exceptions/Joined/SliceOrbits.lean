module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic

@[expose] public section

universe u v w

open Finset

namespace WindowSlices

private def cell {m : ℕ} (X Y : Finset (Fin m)) (j : Fin m) : Bool × Bool :=
  (decide (j ∈ X), decide (j ∈ Y))

private theorem cell_tt {m : ℕ} (X Y : Finset (Fin m)) :
    (univ.filter (fun j => cell X Y j = (true, true))) = X ∩ Y := by
  ext j
  simp [cell, Prod.mk.injEq]

private theorem cell_tf {m : ℕ} (X Y : Finset (Fin m)) :
    (univ.filter (fun j => cell X Y j = (true, false))) = X \ Y := by
  ext j
  simp [cell, Prod.mk.injEq]

private theorem cell_ft {m : ℕ} (X Y : Finset (Fin m)) :
    (univ.filter (fun j => cell X Y j = (false, true))) = Y \ X := by
  ext j
  simp [cell, Prod.mk.injEq, and_comm]

private theorem cell_ff {m : ℕ} (X Y : Finset (Fin m)) :
    (univ.filter (fun j => cell X Y j = (false, false))) = (X ∪ Y)ᶜ := by
  ext j
  simp [cell, Prod.mk.injEq]

/-- Two ordered pairs of sets of the same ranks are in the same permutation
orbit as soon as their intersection sizes coincide. -/
theorem slice_pair_orbit {m : ℕ} {X Y X' Y' : Finset (Fin m)}
    (hx : X.card = X'.card) (hy : Y.card = Y'.card)
    (hxy : (X ∩ Y).card = (X' ∩ Y').card) :
    ∃ e : Equiv.Perm (Fin m), X.map e.toEmbedding = X' ∧ Y.map e.toEmbedding = Y' := by
  have hf (q : Bool × Bool) :
      (univ.filter (fun j => cell X Y j = q)).card =
        (univ.filter (fun j => cell X' Y' j = q)).card := by
    obtain ⟨b₁,b₂⟩ := q
    cases b₁ <;> cases b₂
    · rw [cell_ff, cell_ff, card_compl, card_compl]
      have h₁ := card_union_add_card_inter X Y
      have h₂ := card_union_add_card_inter X' Y'
      omega
    · rw [cell_ft, cell_ft]
      have h₁ := card_sdiff_add_card_inter Y X
      have h₂ := card_sdiff_add_card_inter Y' X'
      rw [inter_comm] at h₁ h₂
      omega
    · rw [cell_tf, cell_tf]
      have h₁ := card_sdiff_add_card_inter X Y
      have h₂ := card_sdiff_add_card_inter X' Y'
      omega
    · rw [cell_tt, cell_tt, hxy]
  have he (q : Bool × Bool) :
      Nonempty ({j // cell X Y j = q} ≃ {j // cell X' Y' j = q}) := by
    exact Fintype.card_eq.mp (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hf q)
  let e : Equiv.Perm (Fin m) := Equiv.ofFiberEquiv fun q => (he q).some
  have hc (j : Fin m) : cell X' Y' (e j) = cell X Y j := Equiv.ofFiberEquiv_map _ j
  refine ⟨e, ?_, ?_⟩
  · apply eq_of_subset_of_card_le ?_ (by simp [hx])
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
    have h := congrArg Prod.fst (hc j)
    simpa [cell, hj] using h
  · apply eq_of_subset_of_card_le ?_ (by simp [hy])
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
    have h := congrArg Prod.snd (hc j)
    simpa [cell, hj] using h

end WindowSlices
