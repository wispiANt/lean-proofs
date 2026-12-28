module

public import Joined.TrialSharedInside

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

/-- A uniform addition outside the current row reaches the uniform
marginal of the next size. -/
theorem trial_private_row_add_marginal {α : Type*} [DecidableEq α]
    (M : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    (𝔼 X ∈ powersetCard k M, 𝔼 x ∈ M \ X, f (insert x X)) =
      𝔼 Y ∈ powersetCard (k + 1) M, f Y := by
  rw [← trial_inside_mark_law M k (fun X x => f (insert x X))]
  refine expect_congr rfl fun Y hY => ?_
  have hne : Y.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hY).2]; omega)
  exact (expect_congr rfl fun x hx => by rw [insert_erase hx]).trans (expect_const hne _)

/-- A uniform deletion from the current row reaches the uniform
marginal of the preceding size. -/
theorem trial_private_row_delete_marginal {α : Type*} [DecidableEq α]
    (M : Finset α) (k : ℕ) (hk : k < M.card) (f : Finset α → ℝ) :
    (𝔼 Y ∈ powersetCard (k + 1) M, 𝔼 y ∈ Y, f (Y.erase y)) =
      𝔼 X ∈ powersetCard k M, f X := by
  rw [trial_inside_mark_law M k (fun X _ => f X)]
  refine expect_congr rfl fun X hX => ?_
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hX
  have hne : (M \ X).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hsub, hcard]; omega)
  exact expect_const hne _

/-- Integrate a test from the last row back along a prescribed list
of one-label private additions and deletions. The operation at each
step uses the current row and the original free population only. -/
noncomputable def trialPrivateRowTest {α : Type*} [DecidableEq α] (M : Finset α)
    (steps : List Bool) (f : Finset α → ℝ) : Finset α → ℝ :=
  match steps with
  | [] => f
  | true :: rest => fun X => 𝔼 x ∈ M \ X, trialPrivateRowTest M rest f (insert x X)
  | false :: rest => fun X => 𝔼 x ∈ X, trialPrivateRowTest M rest f (X.erase x)

/-- The final row reached along any feasible prescribed private path
has its uniform slice marginal. The integer positions record each
intermediate size and enforce feasibility throughout the path. -/
theorem trial_private_row_path_marginal {α : Type*} [DecidableEq α]
    (M : Finset α) (steps : List Bool) (k l : ℕ)
    (f : Finset α → ℝ)
    (hsizes : ∃ sizes : ℕ → ℕ, sizes 0 = k ∧ sizes steps.length = l ∧
      ∀ j (hj : j < steps.length), sizes j ≤ M.card ∧ sizes (j+1) ≤ M.card ∧
        (if steps[j] then sizes (j+1) = sizes j + 1 else sizes j = sizes (j+1) + 1)) :
    (𝔼 X ∈ powersetCard k M, trialPrivateRowTest M steps f X) =
      𝔼 Y ∈ powersetCard l M, f Y := by
  induction steps generalizing k with
  | nil =>
    obtain ⟨sizes, h0, hl, _⟩ := hsizes
    simp only [List.length_nil] at hl
    simp only [h0.symm.trans hl, trialPrivateRowTest]
  | cons add rest ih =>
    obtain ⟨sizes, h0, hl, hs⟩ := hsizes
    have hpaths : ∃ sz : ℕ → ℕ, sz 0 = sizes 1 ∧ sz rest.length = l ∧
        ∀ j (hj : j < rest.length), sz j ≤ M.card ∧ sz (j+1) ≤ M.card ∧
          (if rest[j] then sz (j+1) = sz j + 1 else sz j = sz (j+1) + 1) := by
      refine ⟨fun j => sizes (j+1), rfl, hl, ?_⟩
      intro j hj
      have hi : j + 1 < (add :: rest).length := by simpa only [List.length_cons] using Nat.add_lt_add_right hj 1
      have hstep := hs (j+1) hi
      have hentry : (add :: rest)[j+1]'hi = rest[j] := rfl
      rw [hentry] at hstep
      exact hstep
    have h := hs 0 (by simp)
    cases add with
    | false =>
      simp only [List.getElem_cons_zero, Bool.false_eq_true, ite_false, h0] at h
      rw [h.2.2, trialPrivateRowTest, trial_private_row_delete_marginal _ _ (by omega)]
      exact ih _ hpaths
    | true =>
      simp only [List.getElem_cons_zero, ite_true, h0] at h
      rw [trialPrivateRowTest, trial_private_row_add_marginal, ← h.2.2]
      exact ih _ hpaths

end Window.Pairs
